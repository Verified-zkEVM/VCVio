/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/

module

public import VCVio.CryptoFoundations.PRF
public import VCVio.CryptoFoundations.SymmEncAlg.Deterministic
import VCVio.EvalDist.Monad.Disagreement.Measure

/-!
# CBC mode over a keyed permutation

Cipher block chaining (CBC) encrypts a message of `n` blocks `m₁, …, mₙ` under a keyed permutation
`perm : K → Equiv.Perm B` and an initial value `iv` as the blocks `cᵢ = perm k (mᵢ + cᵢ₋₁)`, with
`c₀ = iv`. Decryption computes `mᵢ = (perm k).symm cᵢ - cᵢ₋₁`. The block type `B` is a parameter:
any finite additive group. The textbook blocks are the `b`-bit strings `Fin b → ZMod 2`, whose
addition is exclusive or.

`CBC.scheme` is a deterministic scheme (`DetSymmEncAlg`) whose key is the pair `(k, iv)`. The
ciphertext is the `n` blocks, without the initial value. Two messages with the same first block
have the same first ciphertext block under one key, so the scheme is secure for one message per
key only.

## Security

For every one-time IND-CPA adversary `adv`, `CBC.IND_CPA_OneTime_Advantage_le` states

  `IND_CPA_OneTime_Advantage adv ≤ 2 * (prfAdvantage (prfReduction adv) + n (n - 1) / 2 / |B|)`,

where the PRF is the forward direction of `perm` (`CBC.forwardPRF`) and `CBC.prfReduction adv` is
a PRF distinguisher that makes at most `n` function queries. In the ideal PRF world the ciphertext
is computed with a lazily sampled random function. Each block input after the first is a fixed
block plus a fresh uniform output block, so it repeats an earlier input with probability at most
the number of earlier inputs divided by `|B|`. Without a repetition every output block is fresh and
uniform. Summed over the blocks, this gives `n (n - 1) / 2 / |B|`
(`CBC.absDiff_prEvent_chainM_randomOracle_le`).

The term `n (n - 1) / 2 / |B|` is `0` for `n ≤ 1`, and the bound says nothing once
`n (n - 1) / 2 ≥ |B|`. For `b = 128` bit blocks and `n = 2 ^ 32` blocks the term is below
`2 ^ (-65)`, so the bound is at most twice the PRF advantage plus `2 ^ (-64)`.

The one-time IND-CPA advantage is the bias `|Pr[b = b'] - Pr[b ≠ b']|`, which is
`2 * |Pr[b = b'] - 1/2|`. `CBC.indDollarAdvantage_oneTimeINDCPAReduction_le` bounds the
real-or-random advantage of the one-query adversary `oneTimeINDCPAReduction adv` without the
factor `2`, by `prfAdvantage (prfReduction adv) + n (n - 1) / 2 / |B|`. This is the normalisation
of the source statement below, which compares real ciphertexts with uniform ones.

## Source

This file adapts the following files of Google DeepMind's code-verification repository at
`808b4b7`:

* `LibsignalBinary/Specifications/CryptoGames/AEAD/CBC.lean`: the statement of cbc_indcpa, which
  `CBC.indDollarAdvantage_oneTimeINDCPAReduction_le` adapts, and the hops cbc_branch_false_eq and
  cbc_branch_true_le, whose counterparts are `CBC.prfRealExperiment_prfReduction` and the
  ideal-world step through `CBC.prfIdealExperiment_prfReduction`.
* `LibsignalBinary/Specifications/CryptoGames/AEAD/CBCDefs.lean`: cbcEncrypt and cbcM, which
  `CBC.chain` and `CBC.chainM` follow, and the reduction cbcRed, which `CBC.prfReduction` recasts
  in the form of `oneTimeINDCPAReduction`.
* `LibsignalBinary/Specifications/CryptoGames/AEAD/CBCDecDefs.lean`: cbcDecryptBlocks, which
  `CBC.unchain` follows.
* `LibsignalBinary/Specifications/CryptoGames/AEAD/CBCDec.lean`: decryption correctness.
  `CBC.unchain_symm_chain` adapts cbcDecryptBlocks_cbcEncrypt, and `CBC.perfectlyCorrect` is the
  counterpart without padding of specCbcFull_correct, the correctness of the padded scheme
  cbcPkcs7.
* `LibsignalBinary/Proofs/CryptoGames/AEAD/CBCProof/Bday.lean`: the birthday step cbcLazy_close,
  which `CBC.absDiff_prEvent_chainM_randomOracle_le` adapts, and the invariant of the induction in
  lazy_miss_le (the first input is not cached, and the bound grows with the cache size), which the
  induction here uses.

The proofs here use the VCVio interfaces: the PRF experiments, the lazy random oracle and
`absDiff_prEvent_bind_le_add_of_disagree`. The changes against the source are:

* The block cipher is a keyed permutation, not a block function, and the PRF is its forward
  direction.
* The block type is a parameter with addition, instead of 128-bit vectors with exclusive or. The
  bit-block case is the corollary `CBC.IND_CPA_OneTime_Advantage_le_two_pow`.
* The scheme decrypts, and `CBC.perfectlyCorrect` proves that decryption inverts encryption. The
  source's scheme of cbc_indcpa, cbcScheme, rejects every ciphertext.
* Messages and ciphertexts are vectors of blocks, also for decryption. Padding and the encoding of
  messages as blocks are not part of the scheme.
* As in the source (its DEV-AEAD8: libsignal derives the initial value with the keys and never
  sends it), the initial value is part of the key and not of the ciphertext.

Security for several messages under one key, padding, and a bound from the PRP advantage of `perm`
are not proved here.

## Main definitions

* `CBC.chain`, `CBC.unchain`: CBC chaining and its inverse.
* `CBC.scheme`: CBC as a deterministic symmetric encryption scheme with key `(k, iv)`.
* `CBC.forwardPRF`: the forward direction of the keyed permutation as a PRF.
* `CBC.prfReduction`: the PRF distinguisher built from a one-time IND-CPA adversary.

## Main statements

* `CBC.perfectlyCorrect`: decryption inverts encryption under every key.
* `CBC.isQueryBoundP_prfReduction`: the reduction makes at most `n` function queries.
* `CBC.absDiff_prEvent_chainM_randomOracle_le`: the birthday step.
* `CBC.indDollarAdvantage_oneTimeINDCPAReduction_le`: the real-or-random bound.
* `CBC.IND_CPA_OneTime_Advantage_le`: one-time IND-CPA security.
* `CBC.IND_CPA_OneTime_Advantage_le_two_pow`: the same bound on `b`-bit blocks.

## References

* M. Bellare, A. Desai, E. Jokipii, P. Rogaway, *A concrete security treatment of symmetric
  encryption*, FOCS 1997.
-/

public section

open OracleComp OracleSpec ENNReal PRFScheme

namespace CBC

variable {K B : Type}

/-! ## Chaining -/

/-- CBC chaining of the blocks `msg` under the block function `f` from the chaining value `prev`:
the output blocks are `cᵢ = f (mᵢ + cᵢ₋₁)` with `c₀ = prev`. -/
@[expose] def chain [Add B] (f : B → B) : {n : ℕ} → B → List.Vector B n → List.Vector B n
  | 0, _, _ => List.Vector.nil
  | _ + 1, prev, msg =>
    let c := f (msg.head + prev)
    c ::ᵥ chain f c msg.tail

/-- CBC chaining with an effectful block function: the same blocks as `chain`, with each call
`f x` an effect. With `f` a function oracle, every block is one oracle query. -/
@[expose] def chainM {m : Type → Type} [Monad m] [Add B] (f : B → m B) :
    {n : ℕ} → B → List.Vector B n → m (List.Vector B n)
  | 0, _, _ => pure List.Vector.nil
  | _ + 1, prev, msg => do
    let c ← f (msg.head + prev)
    let cs ← chainM f c msg.tail
    pure (c ::ᵥ cs)

/-- CBC unchaining of the blocks `ct` under the block function `g` from the chaining value
`prev`: the output blocks are `mᵢ = g cᵢ - cᵢ₋₁` with `c₀ = prev`. -/
@[expose] def unchain [Sub B] (g : B → B) : {n : ℕ} → B → List.Vector B n → List.Vector B n
  | 0, _, _ => List.Vector.nil
  | _ + 1, prev, ct => (g ct.head - prev) ::ᵥ unchain g ct.head ct.tail

/-- Unchaining with the inverse permutation inverts chaining from the same chaining value. -/
theorem unchain_symm_chain [AddGroup B] (e : Equiv.Perm B) {n : ℕ} (prev : B)
    (msg : List.Vector B n) : unchain e.symm prev (chain e prev msg) = msg := by
  induction n generalizing prev with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    simp only [chain, unchain, List.Vector.head_cons, List.Vector.tail_cons,
      Equiv.symm_apply_apply, add_sub_cancel_right, ih]
    exact msg.cons_head_tail

/-- Chaining with the permutation inverts unchaining with its inverse from the same chaining value:
every ciphertext is the encryption of its decryption. -/
theorem chain_unchain_symm [AddGroup B] (e : Equiv.Perm B) {n : ℕ} (prev : B)
    (ct : List.Vector B n) : chain e prev (unchain e.symm prev ct) = ct := by
  induction n generalizing prev with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    simp only [chain, unchain, List.Vector.head_cons, List.Vector.tail_cons, sub_add_cancel,
      Equiv.apply_symm_apply, ih]
    exact ct.cons_head_tail

/-! ## The scheme -/

/-- CBC over the keyed permutation `perm` with key generation `keygen`, on messages of `n`
blocks. The key is a pair `(k, iv)` of a cipher key `k ← keygen` and a uniform initial value
`iv`. Encryption is `chain (perm k) iv`, and decryption is `unchain (perm k).symm iv`.

This departs from CBC with a fresh initial value sent with each ciphertext (Bellare, Desai,
Jokipii and Rogaway 1997): the initial value is part of the key, so the scheme encrypts one
message per key. -/
@[expose] def scheme [Add B] [Sub B] [SampleableType B] (keygen : ProbComp K)
    (perm : K → Equiv.Perm B) (n : ℕ) :
    DetSymmEncAlg (List.Vector B n) (K × B) (List.Vector B n) where
  keygen := do
    let k ← keygen
    let iv ← $ᵗ B
    pure (k, iv)
  encrypt key msg := chain (perm key.1) key.2 msg
  decrypt key ct := some (unchain (perm key.1).symm key.2 ct)

/-- The forward direction of the keyed permutation as a PRF on blocks. -/
@[expose] def forwardPRF (keygen : ProbComp K) (perm : K → Equiv.Perm B) : PRFScheme K B B where
  keygen := keygen
  eval k := perm k

/-- CBC decryption inverts encryption under every key. -/
theorem perfectlyCorrect [AddGroup B] [SampleableType B] (keygen : ProbComp K)
    (perm : K → Equiv.Perm B) (n : ℕ) : (scheme keygen perm n).PerfectlyCorrect :=
  fun key msg => by simp [scheme, unchain_symm_chain]

/-- Decryption recovers every message with probability one, as a monadic scheme. -/
theorem completeWith [AddGroup B] [SampleableType B] (keygen : ProbComp K)
    (perm : K → Equiv.Perm B) (n : ℕ) [MeasurableSpace (List.Vector B n)] :
    (scheme keygen perm n).toSymmEncAlg.completeWith ProbabilitySemantics.freeM :=
  DetSymmEncAlg.completeWith_toSymmEncAlg _ (perfectlyCorrect keygen perm n)

/-! ## The PRF reduction -/

/-- The PRF distinguisher built from a one-time IND-CPA adversary against CBC. It samples the
initial value `iv`, the hidden bit `b` and the adversary's two messages, computes the challenge
ciphertext with `chainM` and the function oracle as the block function, and outputs whether the
adversary's guess is `b`. -/
@[expose] def prfReduction [Add B] [Sub B] [SampleableType B] {keygen : ProbComp K}
    {perm : K → Equiv.Perm B} {n : ℕ}
    (adv : (scheme keygen perm n).toSymmEncAlg.IND_CPA_OneTime_Adversary) :
    PRFAdversary B B :=
  (do
    let iv ← liftComp ($ᵗ B) (PRFOracleSpec B B)
    let b ← liftComp ($ᵗ Bool) (PRFOracleSpec B B)
    let msgs ← liftComp adv.chooseMessages (PRFOracleSpec B B)
    let c ← chainM functionQuery iv (if b then msgs.1 else msgs.2.1)
    let b' ← liftComp (adv.distinguish msgs.2.2 c) (PRFOracleSpec B B)
    pure (b == b') : OracleComp (PRFOracleSpec B B) Bool)

/-- Chaining through the function oracle makes at most one function query per block. -/
theorem isQueryBoundP_chainM_functionQuery [Add B] {n : ℕ} (prev : B) (msg : List.Vector B n) :
    IsQueryBoundP (chainM (functionQuery (R := B)) prev msg) (·.isRight) n := by
  induction n generalizing prev with
  | zero => exact isQueryBoundP_pure _ _ _
  | succ n ih =>
    exact isQueryBoundP_bind_le (isQueryBoundP_functionQuery _)
      (fun c _ => isQueryBoundP_bind (ih c msg.tail) fun _ _ => isQueryBoundP_pure _ _ 0)
      (by omega)

/-- The PRF reduction makes at most `n` function queries, at most one per message block. -/
theorem isQueryBoundP_prfReduction [Add B] [Sub B] [SampleableType B] {keygen : ProbComp K}
    {perm : K → Equiv.Perm B} {n : ℕ}
    (adv : (scheme keygen perm n).toSymmEncAlg.IND_CPA_OneTime_Adversary) :
    IsQueryBoundP (prfReduction adv) (·.isRight) n := by
  have hlift : ∀ {α : Type} (oa : ProbComp α),
      IsQueryBoundP (liftComp oa (PRFOracleSpec B B)) (·.isRight) 0 :=
    fun oa => isQueryBoundP_liftM_isRight oa
  unfold prfReduction
  refine isQueryBoundP_bind_le (hlift _) (fun iv _ => ?_) (zero_add n).le
  refine isQueryBoundP_bind_le (hlift _) (fun b _ => ?_) (zero_add n).le
  refine isQueryBoundP_bind_le (hlift _) (fun msgs _ => ?_) (zero_add n).le
  exact isQueryBoundP_bind (isQueryBoundP_chainM_functionQuery _ _) fun c _ =>
    isQueryBoundP_bind_zero _ _ (hlift _) fun _ => isQueryBoundP_pure _ _ 0

/-- The real PRF oracle answers the chain of function queries with the chain of the keyed
function. -/
theorem simulateQ_prfRealQueryImpl_chainM [Add B] (prf : PRFScheme K B B) (k : K) {n : ℕ}
    (prev : B) (msg : List.Vector B n) :
    simulateQ (prf.prfRealQueryImpl k) (chainM functionQuery prev msg) =
      pure (chain (prf.eval k) prev msg) := by
  induction n generalizing prev with
  | zero => simp [chainM, chain]
  | succ n ih => simp [chainM, chain, ih]

/-- The ideal PRF oracle answers the chain of function queries with the chain of the lazy random
function. -/
theorem simulateQ_prfIdealQueryImpl_chainM [Add B] [DecidableEq B] [SampleableType B] {n : ℕ}
    (prev : B) (msg : List.Vector B n) :
    simulateQ (prfIdealQueryImpl (D := B) (R := B)) (chainM functionQuery prev msg) =
      chainM (fun x => (B →ₒ B).randomOracle x) prev msg := by
  induction n generalizing prev with
  | zero => simp [chainM]
  | succ n ih => simp [chainM, ih]

section experiments

variable [Add B] [Sub B] [SampleableType B] {keygen : ProbComp K} {perm : K → Equiv.Perm B}
  {n : ℕ}

/-- In the real PRF world, the reduction is the one-time IND-CPA game of CBC. -/
theorem prfRealExperiment_prfReduction
    (adv : (scheme keygen perm n).toSymmEncAlg.IND_CPA_OneTime_Adversary) :
    (forwardPRF keygen perm).prfRealExperiment (prfReduction adv) =
      SymmEncAlg.IND_CPA_OneTime_Game adv := by
  simp only [prfRealExperiment, prfReduction, simulateQ_bind, simulateQ_pure,
    simulateQ_prfRealQueryImpl_liftComp, simulateQ_prfRealQueryImpl_chainM]
  simp [SymmEncAlg.IND_CPA_OneTime_Game, scheme, forwardPRF]

/-- In the ideal PRF world, the reduction computes the challenge ciphertext with the lazy random
function from the empty cache. -/
theorem prfIdealExperiment_prfReduction [DecidableEq B]
    (adv : (scheme keygen perm n).toSymmEncAlg.IND_CPA_OneTime_Adversary) :
    prfIdealExperiment (prfReduction adv) = (do
      let iv ← $ᵗ B
      let b ← $ᵗ Bool
      let msgs ← adv.chooseMessages
      let c ← (chainM (fun x => (B →ₒ B).randomOracle x) iv
        (if b then msgs.1 else msgs.2.1)).run' ∅
      let b' ← adv.distinguish msgs.2.2 c
      pure (b == b')) := by
  simp only [prfIdealExperiment, prfReduction, simulateQ_bind, simulateQ_pure,
    simulateQ_prfIdealQueryImpl_liftComp, simulateQ_prfIdealQueryImpl_chainM, StateT.run'_eq,
    StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_pure, map_bind, bind_assoc,
    pure_bind, map_pure, bind_map_left]

end experiments

/-! ## The birthday step -/

/-- A uniform sample of vectors of length `0` followed by `F` has the distribution of `F` at the
empty vector. -/
private lemma uniformSample_vector_zero_bind_evalDistEq [SampleableType B] {β : Type}
    (F : List.Vector B 0 → ProbComp β) : ($ᵗ (List.Vector B 0) >>= F) =ᵈ F List.Vector.nil := by
  have h : ($ᵗ (List.Vector B 0) >>= F) = ($ᵗ (List.Vector B 0) >>= fun _ => F List.Vector.nil) :=
    bind_congr fun cs => by rw [Subsingleton.elim cs List.Vector.nil]
  rw [h]
  exact OracleComp.EvalDistEq.bind_const _ _

section groupBlocks

variable [AddGroup B] [SampleableType B]

section birthday

/-- One block of `chainM` with the lazy random function, at an input the cache does not hold: a
fresh uniform output block, cached at that input. -/
private lemma run'_chainM_randomOracle_succ_bind [DecidableEq B] {β : Type}
    (cache : (B →ₒ B).QueryCache) (prev : B) {n : ℕ} (msg : List.Vector B (n + 1))
    (hx : cache (msg.head + prev) = none)
    (F : List.Vector B (n + 1) → ProbComp β) :
    ((chainM (fun x => (B →ₒ B).randomOracle x) prev msg).run' cache >>= F) =
      (($ᵗ B : ProbComp B) >>= fun c =>
        (chainM (fun x => (B →ₒ B).randomOracle x) c msg.tail).run'
          (cache.cacheQuery (msg.head + prev) c) >>= fun cs => F (c ::ᵥ cs)) := by
  simp [chainM, StateT.run'_eq, hx]

/-- The birthday step from a cache whose inputs lie in `S`, when the first block input is not in
`S`: after `j` blocks the cache holds at most `|S| + j` inputs, so the next block input, a fixed
block plus a fresh uniform output block, is cached with probability at most `(|S| + j) / |B|`. -/
private lemma absDiff_prEvent_chainM_randomOracle_succ_le [Fintype B] [DecidableEq B]
    {β : Type} (q : β → Prop) (n : ℕ)
    (S : Finset B) (cache : (B →ₒ B).QueryCache) (hcache : ∀ x ∉ S, cache x = none) (prev : B)
    (msg : List.Vector B (n + 1)) (hfresh : msg.head + prev ∉ S)
    (F : List.Vector B (n + 1) → ProbComp β) :
    ENNReal.absDiff
        (Pr{let y ← (chainM (fun x => (B →ₒ B).randomOracle x) prev msg).run' cache >>= F}[q y])
        (Pr{let y ← $ᵗ (List.Vector B (n + 1)) >>= F}[q y]) ≤
      ((n * S.card + (n + 1).choose 2 : ℕ) : ℝ≥0∞) / Fintype.card B := by
  have hunif : ∀ {m : ℕ} (G : List.Vector B (m + 1) → ProbComp β),
      Pr{let y ← $ᵗ (List.Vector B (m + 1)) >>= G}[q y] =
        Pr{let y ← ($ᵗ B : ProbComp B) >>= fun c =>
          $ᵗ (List.Vector B m) >>= fun cs => G (c ::ᵥ cs)}[q y] := fun G => by
    rw [(EvalDistEq.bind_left (SampleableType.evalDistEq_uniformSample_vector_succ _) G).prEvent_eq]
    simp [bind_assoc]
  induction n generalizing S cache prev with
  | zero =>
    rw [run'_chainM_randomOracle_succ_bind cache prev msg (hcache _ hfresh), hunif]
    rw [(EvalDistEq.bind_right _ fun c =>
      uniformSample_vector_zero_bind_evalDistEq fun cs => F (c ::ᵥ cs)).prEvent_eq]
    simp [chainM, StateT.run'_eq]
  | succ n ih =>
    rw [run'_chainM_randomOracle_succ_bind cache prev msg (hcache _ hfresh), hunif]
    have hcard : (insert (msg.head + prev) S).card = S.card + 1 :=
      Finset.card_insert_of_notMem hfresh
    have hD : Pr{let c ← ($ᵗ B : ProbComp B)}[msg.tail.head + c ∈ insert (msg.head + prev) S] =
        ((S.card : ℝ≥0∞) + 1) / Fintype.card B := by
      have h := SampleableType.prEvent_uniformSample_equiv (Equiv.addLeft msg.tail.head)
        (· ∈ insert (msg.head + prev) S)
      simp only [Equiv.coe_addLeft] at h
      rw [h, SampleableType.prEvent_uniformSample, Finset.filter_mem_eq_inter, Finset.univ_inter,
        hcard, Nat.cast_add, Nat.cast_one]
    refine (absDiff_prEvent_bind_le_add_of_disagree
      (D := fun c => msg.tail.head + c ∈ insert (msg.head + prev) S) hD.le
      fun c _ hc => ih (insert (msg.head + prev) S) _ (fun x hx => ?_) c msg.tail hc
        (fun cs => F (c ::ᵥ cs))).trans_eq ?_
    · have hne : x ≠ msg.head + prev := fun h => hx (h ▸ Finset.mem_insert_self _ _)
      rw [QueryCache.cacheQuery_of_ne cache c hne]
      exact hcache x fun h => hx (Finset.mem_insert_of_mem h)
    · rw [hcard, ← Nat.cast_one, ← Nat.cast_add, ENNReal.div_add_div_same, ← Nat.cast_add,
        Nat.choose_succ_succ (n + 1) 1, Nat.choose_one_right]
      congr 2
      ring

/-- **The birthday step.** With the lazy random function from the empty cache as the block
function, the `n` output blocks of `chainM` from any chaining value and on any message are within
`n (n - 1) / 2 / |B|` of `n` independent uniform blocks, under every continuation `F` and for
every event `q`. The bound is `0` for `n ≤ 1` and says nothing once `n (n - 1) / 2 ≥ |B|`. -/
theorem absDiff_prEvent_chainM_randomOracle_le [Fintype B] [DecidableEq B] (prev : B) {n : ℕ}
    (msg : List.Vector B n) {β : Type} (F : List.Vector B n → ProbComp β) (q : β → Prop) :
    ENNReal.absDiff
        (Pr{let y ← (chainM (fun x => (B →ₒ B).randomOracle x) prev msg).run' ∅ >>= F}[q y])
        (Pr{let y ← $ᵗ (List.Vector B n) >>= F}[q y]) ≤
      ((n * (n - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card B := by
  cases n with
  | zero =>
    rw [(uniformSample_vector_zero_bind_evalDistEq F).prEvent_eq]
    simp [chainM, StateT.run'_eq]
  | succ n =>
    refine (absDiff_prEvent_chainM_randomOracle_succ_le q n ∅ ∅ (fun _ _ => by simp) prev msg
      (by simp) F).trans_eq ?_
    rw [Finset.card_empty, mul_zero, zero_add, Nat.choose_two_right]

end birthday

/-! ## Security -/

variable {keygen : ProbComp K} {perm : K → Equiv.Perm B} {n : ℕ}

/-- **One-time IND$-CPA security of CBC**, for the one-query IND$-CPA adversary
`oneTimeINDCPAReduction adv` built from a one-time IND-CPA adversary `adv`: its advantage is at
most the PRF advantage of `prfReduction adv` against the forward direction of `perm`, plus
`n (n - 1) / 2 / |B|`. The second term is `0` for `n ≤ 1` and says nothing once
`n (n - 1) / 2 ≥ |B|`. -/
theorem indDollarAdvantage_oneTimeINDCPAReduction_le [Fintype B] [DecidableEq B]
    (adv : (scheme keygen perm n).toSymmEncAlg.IND_CPA_OneTime_Adversary) :
    (scheme keygen perm n).indDollarAdvantage
        ((scheme keygen perm n).oneTimeINDCPAReduction adv) ≤
      (forwardPRF keygen perm).prfAdvantage (prfReduction adv) +
        ((n * (n - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card B := by
  have hideal : Pr{let x ← (DetSymmEncAlg.indDollarIdealExperiment
      ((scheme keygen perm n).oneTimeINDCPAReduction adv))}[x = true] =
      Pr{let x ← (($ᵗ B : ProbComp B) >>= fun _ => (do
        let b ← $ᵗ Bool
        let msgs ← adv.chooseMessages
        let c ← $ᵗ (List.Vector B n)
        let b' ← adv.distinguish msgs.2.2 c
        pure (b == b') : ProbComp Bool))}[x = true] := by
    rw [(OracleComp.EvalDistEq.bind_const ($ᵗ B : ProbComp B) _).prEvent_eq]
    congr 1
    simp [DetSymmEncAlg.indDollarIdealExperiment, DetSymmEncAlg.oneTimeINDCPAReduction]
  rw [DetSymmEncAlg.indDollarAdvantage,
    DetSymmEncAlg.indDollarRealExperiment_oneTimeINDCPAReduction,
    ← prfRealExperiment_prfReduction]
  refine (MeasureTheory.Measure.boolDist_triangle _ 𝒟[prfIdealExperiment (prfReduction adv)]
    _).trans (add_le_add le_rfl ?_)
  rw [boolDist_evalDist_eq_absDiff, prfIdealExperiment_prfReduction, hideal]
  refine absDiff_prEvent_bind_le fun iv _ => ?_
  refine absDiff_prEvent_bind_le fun b _ => ?_
  refine absDiff_prEvent_bind_le fun msgs _ => ?_
  exact absDiff_prEvent_chainM_randomOracle_le iv _ _ _

/-- **One-time IND-CPA security of CBC.** For every one-time IND-CPA adversary `adv`, the
advantage is at most twice the PRF advantage of `prfReduction adv` against the forward direction
of `perm`, plus twice `n (n - 1) / 2 / |B|`. The factor `2` comes from the advantage
`IND_CPA_OneTime_Advantage`, the bias `|Pr[b = b'] - Pr[b ≠ b']|`, which is twice the advantage
`|Pr[b = b'] - 1/2|`. The second term is `0` for `n ≤ 1` and says nothing once
`n (n - 1) / 2 ≥ |B|`. -/
theorem IND_CPA_OneTime_Advantage_le [Fintype B] [DecidableEq B]
    (adv : (scheme keygen perm n).toSymmEncAlg.IND_CPA_OneTime_Adversary) :
    SymmEncAlg.IND_CPA_OneTime_Advantage adv ≤
      2 * ((forwardPRF keygen perm).prfAdvantage (prfReduction adv) +
        ((n * (n - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card B) := by
  rw [DetSymmEncAlg.IND_CPA_OneTime_Advantage_eq_two_mul_indDollarAdvantage]
  gcongr
  exact indDollarAdvantage_oneTimeINDCPAReduction_le adv

end groupBlocks

/-- **One-time IND-CPA security of CBC on `b`-bit blocks**, the blocks `Fin b → ZMod 2` with
exclusive or as addition: `IND_CPA_OneTime_Advantage_le` with `|B| = 2 ^ b`. -/
theorem IND_CPA_OneTime_Advantage_le_two_pow {K : Type} {b n : ℕ} {keygen : ProbComp K}
    {perm : K → Equiv.Perm (Fin b → ZMod 2)}
    (adv : (scheme keygen perm n).toSymmEncAlg.IND_CPA_OneTime_Adversary) :
    SymmEncAlg.IND_CPA_OneTime_Advantage adv ≤
      2 * ((forwardPRF keygen perm).prfAdvantage (prfReduction adv) +
        ((n * (n - 1) / 2 : ℕ) : ℝ≥0∞) / 2 ^ b) := by
  have h := IND_CPA_OneTime_Advantage_le adv
  rwa [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at h

end CBC
