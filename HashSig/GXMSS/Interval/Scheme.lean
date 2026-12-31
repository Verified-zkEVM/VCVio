/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import HashSig.GXMSS.Interval.Merkle.Pruned
public import HashSig.GXMSS.Scheme

/-!
# Generalized XMSS with an active epoch interval

The scheme `GXMSS.scheme` restricted to an interval `I` of active epochs. Key generation samples
one digest (a filler) for the root of each maximal subtree that contains no active epoch, and the
public root and the authentication paths are computed in the tree that uses those fillers in place
of the subtrees. Signing fails outside `I`, and verification is `GXMSS.verify`. At the full interval
there are no fillers and the scheme is `GXMSS.scheme` (`intervalKeygen_full`, `intervalSign_full`).

Key generation samples chain starts for all `2 ^ h` epochs. The secret key stores the starts and
the function that computes their endpoints. For the public root, `intervalKeys` calls
`GXMSS.IntervalMerkle.prunedRoot` at height `h` and index zero. This traversal reads endpoints
only at active epochs and takes the filler at each frontier node. The result equals
`GXMSS.IntervalMerkle.root` (`intervalKeys_eq`). This file does not model the cost of key
generation.

For fixed fillers, the public key and the signatures at active epochs depend only on the chain
starts at active epochs (`publicKey_eq_of_active_starts_eq`,
`signatureOfWord_eq_of_active_starts_eq`).

DKKW25 (ePrint 2025/055, Construction 3) has no active interval. The tree follows the sparse tree
of the leanSig implementation (`leanEthereum/leanSig`, `src/symmetric/tweak_hash_tree.rs`), which
pads each layer of the active range with at most one random node on either side.
-/

public section

namespace GXMSS.Interval

open GXMSS.IntervalMerkle IncomparableEncoding

variable {PP T X H M R : Type} {h w v : ℕ}

/-- The number of triples of an active epoch, a chain and a chain position other than zero. -/
@[expose] def activeChainPositionCount (I : NonemptyInterval (Fin (2 ^ h))) (w v : ℕ) : ℕ :=
  activeEpochCount I * v * (2 ^ w - 1)

/-- At the full interval the count is `2 ^ h * v * (2 ^ w - 1)`. -/
@[simp] theorem activeChainPositionCount_full (h w v : ℕ) :
    activeChainPositionCount (no_index (⊤ : NonemptyInterval (Fin (2 ^ h)))) w v =
      2 ^ h * v * (2 ^ w - 1) := by
  simp [activeChainPositionCount]

/-- Extend active starts deterministically; inactive epochs copy the first active epoch. -/
@[expose] def extendStarts (I : NonemptyInterval (Fin (2 ^ h)))
    (active : Fin (activeEpochCount I) → Fin v → H) :
    Fin (2 ^ h) → Fin v → H := fun ep chain =>
  if he : ep ∈ I then
    active ⟨ep.val - I.fst.val, by
      have := I.fst_le_snd
      rcases he with ⟨ha, hb⟩
      simp only [Fin.le_def] at ha hb
      simp only [activeEpochCount]
      omega⟩ chain
  else active ⟨0, by simp [activeEpochCount]⟩ chain

/-- Active setup data are recovered exactly from the deterministic extension. -/
theorem extendStarts_activeEpoch (I : NonemptyInterval (Fin (2 ^ h)))
    (active : Fin (activeEpochCount I) → Fin v → H)
    (i : Fin (activeEpochCount I)) (chain : Fin v) :
    extendStarts I active (activeEpoch I i) chain = active i chain := by
  rw [extendStarts, dite_eq_left (activeEpoch_isActive I i)]
  simp [activeEpoch]

/-- Restrict any complete array to its active rows. -/
@[expose] def restrictStarts (I : NonemptyInterval (Fin (2 ^ h))) (full : Fin (2 ^ h) → Fin v → H) :
    Fin (activeEpochCount I) → Fin v → H := fun i => full (activeEpoch I i)

/-- Replacing inactive entries leaves every active start unchanged. -/
theorem extendStarts_restrictStarts_active (I : NonemptyInterval (Fin (2 ^ h)))
    (full : Fin (2 ^ h) → Fin v → H) (ep : Fin (2 ^ h)) (he : ep ∈ I) :
    extendStarts I (restrictStarts I full) ep = full ep := by
  funext chain
  unfold extendStarts
  rw [dite_eq_left he]
  unfold restrictStarts
  congr 2
  apply Fin.ext
  rcases he with ⟨ha, hb⟩
  simp only [activeEpoch] at *
  omega

/-- A `GXMSS.SecretKey` for all `2 ^ h` epochs together with the fillers of interval `I`. -/
structure IntervalSecretKey (PP H : Type) (h v : ℕ) (I : NonemptyInterval (Fin (2 ^ h))) where
  /-- Chain starts and endpoints for every epoch. -/
  complete : SecretKey PP H h v
  /-- One digest for the root of each maximal inactive subtree. -/
  fillers : Fillers I H

/-- The key pair determined by a public seed, chain starts and fillers. The public root is the root
of the tree with fillers, computed by `GXMSS.IntervalMerkle.prunedRoot`, which returns the filler
at each frontier node without descending into its subtree. -/
@[expose] def intervalKeys (hash : HashInstance PP T X H h w v) (I : NonemptyInterval (Fin (2 ^ h)))
    (pp : PP)
    (starts : Fin (2 ^ h) → Fin v → H) (fillers : Fillers I H) :
    GXMSS.PublicKey PP H × IntervalSecretKey PP H h v I :=
  -- Projecting the secret key from `GXMSS.keys` would also compute the complete Merkle root.
  let sk : SecretKey PP H h v := ⟨pp, starts, GXMSS.endpoints hash pp starts⟩
  (⟨GXMSS.IntervalMerkle.prunedRoot hash I pp sk.endpoints fillers h 0, pp⟩, ⟨sk, fillers⟩)

/-- The public root of `intervalKeys` is `GXMSS.IntervalMerkle.root` of the tree with fillers, so
the key pair is the one that root determines. -/
theorem intervalKeys_eq (hash : HashInstance PP T X H h w v) (I : NonemptyInterval (Fin (2 ^ h)))
    (pp : PP)
    (starts : Fin (2 ^ h) → Fin v → H) (fillers : Fillers I H) :
    intervalKeys hash I pp starts fillers =
      (⟨GXMSS.IntervalMerkle.root hash I pp (keys hash pp starts).2.endpoints fillers, pp⟩,
        ⟨(keys hash pp starts).2, fillers⟩) := by
  simp only [intervalKeys, keys, GXMSS.IntervalMerkle.root,
    GXMSS.IntervalMerkle.prunedRoot_eq_subtreeRoot]

/-- Sample a public seed, all chain starts, and an independent root at each frontier node. -/
@[expose] def intervalKeygen [SampleableType H] (hash : HashInstance PP T X H h w v)
    (I : NonemptyInterval (Fin (2 ^ h))) : ProbComp
    (GXMSS.PublicKey PP H × IntervalSecretKey PP H h v I) := do
  let pp ← (HashInstance.thf hash).seedGen
  let starts ← GXMSS.sampleStarts H h v
  let fillers ← GXMSS.IntervalMerkle.sampleFillers I H
  pure (intervalKeys hash I pp starts fillers)

/-- The signature for an encoded word: the chain values of `GXMSS.signatureOfWord`, with the
authentication path taken in the tree with fillers. -/
@[expose] def signatureOfWord (hash : HashInstance PP T X H h w v)
    (I : NonemptyInterval (Fin (2 ^ h))) (sk : IntervalSecretKey PP H h v I) (ep : Fin (2 ^ h))
    (wr : Codeword v (2 ^ w) × R) : GXMSS.Signature R H h v :=
  { GXMSS.signatureOfWord hash sk.complete ep wr with
    path := GXMSS.IntervalMerkle.authPath hash I sk.complete.seed sk.complete.endpoints
      sk.fillers ep }

/-- Signing at an active epoch runs the encoding's retry loop as `GXMSS.sign` does. At an
inactive epoch it returns `none` without sampling. -/
@[expose] def intervalSign [SampleableType R] (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K : ℕ)
    (I : NonemptyInterval (Fin (2 ^ h))) (sk : IntervalSecretKey PP H h v I) (ep : Fin (2 ^ h))
    (msg : M) :
    ProbComp (Option (GXMSS.Signature R H h v)) :=
  if ep ∈ I then
    Option.map (signatureOfWord hash I sk ep) <$> enc.retry ($ᵗ R) sk.complete.seed msg ep K
  else pure none

/-- Generalized XMSS with active interval `I` as a synchronized signature scheme. Verification
is `GXMSS.verify` at every epoch, active or not. -/
@[expose] def intervalScheme [SampleableType H] [SampleableType R] [DecidableEq H]
    (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K : ℕ)
    (I : NonemptyInterval (Fin (2 ^ h))) :
    SyncSignatureAlg ProbComp M (GXMSS.PublicKey PP H) (IntervalSecretKey PP H h v I)
      (GXMSS.Signature R H h v) (Fin (2 ^ h)) where
  keygen := intervalKeygen hash I
  sign := intervalSign hash enc K I
  verify := GXMSS.verify hash enc

/-- At an inactive epoch, `intervalSign` is `pure none`. -/
theorem intervalSign_not_isActive [SampleableType R] (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K : ℕ)
    (I : NonemptyInterval (Fin (2 ^ h))) (sk : IntervalSecretKey PP H h v I) (ep : Fin (2 ^ h))
    (msg : M)
    (he : ep ∉ I) : intervalSign hash enc K I sk ep msg = pure none := by
  simp [intervalSign, he]

/-- The seeds agree, the stored endpoints are the full chains of the starts, and the public root
is the root of the tree with fillers. -/
@[expose] def IntervalConsistent (hash : HashInstance PP T X H h w v)
    (I : NonemptyInterval (Fin (2 ^ h)))
    (pk : GXMSS.PublicKey PP H) (sk : IntervalSecretKey PP H h v I) : Prop :=
  pk.seed = sk.complete.seed ∧
    sk.complete.endpoints = GXMSS.endpoints hash sk.complete.seed sk.complete.starts ∧
    pk.root = GXMSS.IntervalMerkle.root hash I sk.complete.seed sk.complete.endpoints sk.fillers

/-- The key pair `intervalKeys` is consistent. -/
theorem intervalConsistent_intervalKeys (hash : HashInstance PP T X H h w v)
    (I : NonemptyInterval (Fin (2 ^ h)))
    (pp : PP) (starts : Fin (2 ^ h) → Fin v → H) (fillers : Fillers I H) :
    IntervalConsistent hash I (intervalKeys hash I pp starts fillers).1
      (intervalKeys hash I pp starts fillers).2 := by
  simp [IntervalConsistent, intervalKeys_eq, keys]

/-- At an active epoch, a word and randomizer that encode the message give a signature that
verifies under every consistent key. -/
theorem verify_signatureOfWord_isActive [DecidableEq H]
    (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (I : NonemptyInterval (Fin (2 ^ h))) (pk : GXMSS.PublicKey PP H)
    (sk : IntervalSecretKey PP H h v I)
    (hc : IntervalConsistent hash I pk sk) (ep : Fin (2 ^ h)) (he : ep ∈ I)
    (msg : M) (wr : Codeword v (2 ^ w) × R)
    (hw : enc.encode sk.complete.seed msg wr.2 ep = some wr.1) :
    GXMSS.verify hash enc pk ep msg (signatureOfWord hash I sk ep wr) = true := by
  rcases hc with ⟨hseed, hend, hroot⟩
  simp only [GXMSS.verify, signatureOfWord, GXMSS.signatureOfWord, hseed, hw]
  rw [GXMSS.chain_complete_eq_endpoints hash sk.complete hend,
    GXMSS.IntervalMerkle.recoverRoot_authPath_isActive hash I sk.complete.seed
      sk.complete.endpoints sk.fillers ep he, hroot]
  simp

/-- Equal active starts yield equal active endpoint vectors under the same public seed. -/
theorem endpoints_eq_of_active_starts_eq (hash : HashInstance PP T X H h w v)
    (I : NonemptyInterval (Fin (2 ^ h))) (pp : PP) (xs ys : Fin (2 ^ h) → Fin v → H)
    (hactive : ∀ ep, ep ∈ I → xs ep = ys ep) :
    ∀ ep, ep ∈ I → GXMSS.endpoints hash pp xs ep = GXMSS.endpoints hash pp ys ep := by
  intro ep he
  funext chain
  simp only [GXMSS.endpoints]
  rw [hactive ep he]

/-- For fixed fillers, the public key depends only on the starts at active epochs. -/
theorem publicKey_eq_of_active_starts_eq (hash : HashInstance PP T X H h w v)
    (I : NonemptyInterval (Fin (2 ^ h))) (pp : PP) (xs ys : Fin (2 ^ h) → Fin v → H)
    (fillers : Fillers I H)
    (hactive : ∀ ep, ep ∈ I → xs ep = ys ep) :
    (intervalKeys hash I pp xs fillers).1 =
      (intervalKeys hash I pp ys fillers).1 := by
  have hroot := GXMSS.IntervalMerkle.root_eq_of_active_endpoints_eq hash I pp _ _ fillers
    (endpoints_eq_of_active_starts_eq hash I pp xs ys hactive)
  rw [intervalKeys_eq, intervalKeys_eq]
  exact congrArg (fun root => GXMSS.PublicKey.mk root pp) hroot

/-- For fixed fillers, the signature of a word at an active epoch depends only on the starts at
active epochs. -/
theorem signatureOfWord_eq_of_active_starts_eq (hash : HashInstance PP T X H h w v)
    (I : NonemptyInterval (Fin (2 ^ h))) (pp : PP) (xs ys : Fin (2 ^ h) → Fin v → H)
    (fillers : Fillers I H)
    (hactive : ∀ ep, ep ∈ I → xs ep = ys ep)
    (ep : Fin (2 ^ h)) (he : ep ∈ I) (wr : Codeword v (2 ^ w) × R) :
    GXMSS.Interval.signatureOfWord hash I (intervalKeys hash I pp xs fillers).2 ep wr =
      GXMSS.Interval.signatureOfWord hash I (intervalKeys hash I pp ys fillers).2 ep wr := by
  have hpath := GXMSS.IntervalMerkle.authPath_eq_of_active_endpoints_eq hash I pp _ _ fillers
    (endpoints_eq_of_active_starts_eq hash I pp xs ys hactive) ep he
  simp only [GXMSS.Interval.signatureOfWord, intervalKeys, GXMSS.signatureOfWord]
  rw [hactive ep he, hpath]

/-- At the full interval, `intervalKeys` with its filler table dropped is `GXMSS.keys`. -/
theorem intervalKeys_full (hash : HashInstance PP T X H h w v) (pp : PP)
    (starts : Fin (2 ^ h) → Fin v → H)
    (fillers : Fillers ⊤ H) :
    ((intervalKeys hash ⊤ pp starts fillers).1,
      (intervalKeys hash ⊤ pp starts fillers).2.complete) =
      keys hash pp starts := by
  simp [intervalKeys_eq, keys, GXMSS.IntervalMerkle.root_full]

/-- At the full interval, `signatureOfWord` is `GXMSS.signatureOfWord`. -/
theorem signatureOfWord_full (hash : HashInstance PP T X H h w v)
    (sk : IntervalSecretKey PP H h v ⊤) (ep : Fin (2 ^ h))
    (wr : Codeword v (2 ^ w) × R) :
    signatureOfWord hash ⊤ sk ep wr =
      GXMSS.signatureOfWord hash sk.complete ep wr := by
  simp [signatureOfWord, GXMSS.IntervalMerkle.authPath_full, GXMSS.signatureOfWord]

/-- At the full interval, `intervalSign` is `GXMSS.sign` as a program. -/
theorem intervalSign_full [SampleableType R] (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K : ℕ)
    (sk : IntervalSecretKey PP H h v ⊤) (ep : Fin (2 ^ h)) (msg : M) :
    intervalSign hash enc K ⊤ sk ep msg =
      sign hash enc K sk.complete ep msg := by
  simp only [intervalSign, ite_eq_left (GXMSS.IntervalMerkle.Epoch.isActive_full ep), sign]
  congr 1
  funext o
  cases o with
  | none => rfl
  | some wr => simp [signatureOfWord_full]

/-- At the full interval, key generation with the filler table dropped is `GXMSS.keygen` as a
program. -/
theorem intervalKeygen_full [SampleableType H]
    (hash : HashInstance PP T X H h w v) :
    (fun ks => (ks.1, ks.2.complete)) <$>
      intervalKeygen hash ⊤ = keygen hash := by
  simp [intervalKeygen, keygen, GXMSS.IntervalMerkle.sampleFillers_full,
    intervalKeys_full, monad_norm]

end GXMSS.Interval
