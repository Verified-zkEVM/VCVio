/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import HashSig.GXMSS.Security.Auxiliary.ChainSelection
public import HashSig.GXMSS.Security.Interval.Auxiliary.Interaction

/-!
# Splicing a challenge into a chain

The chain reductions of interval generalized XMSS embed a challenge in the key: on the guessed
chain, the value after the guessed step is the challenge's answer, and the chain continues from it
(`GXMSS.Reductions.splicedChainValue`). The public root and paths are computed from the spliced
endpoints. In `GXMSS.Interval.Reductions.chainSpliceView` the adversary receives this public key
and its signing queries use the spliced chains. With the honest answer the interaction agrees
with the ordinary one (`GXMSS.Interval.Reductions.chainSpliceView_honest`). Every successful
signing record holds a signature of a codeword that the encoding emits for its message.
-/

public section
namespace GXMSS.Reductions
open OracleComp OracleSpec IncomparableEncoding SyncSignatureAlg
variable {PP T X H M R : Type} {h w v : ℕ}

/-- The value at `position` of the chain of epoch `ep` and label `i`, spliced at `guess`: on the
guessed chain, the chain from the start up to the guessed step and the chain from `answer` after
it; on every other chain, the chain from the start. -/
private def splicedChainValue (hash : HashInstance PP T X H h w v) (pp : PP)
    (guess : Guess h w v) (answer : H) (starts : Fin (2 ^ h) → Fin v → H)
    (ep : Fin (2 ^ h)) (i : Fin v) (position : ℕ) : H :=
  if _htarget : ep = guess.epoch ∧ i = guess.chain then
    if position < (guess.position).val + 1 then
      hash.chain pp ep i 0 position (starts ep i)
    else hash.chain pp ep i ((guess.position).val + 1)
      (position - ((guess.position).val + 1)) answer
  else hash.chain pp ep i 0 position (starts ep i)

/-- Supplying the honest response at a cut reproduces every original chain prefix. -/
private theorem splicedChainValue_honest
    (hash : HashInstance PP T X H h w v) (pp : PP)
    (guess : Guess h w v) (starts : Fin (2 ^ h) → Fin v → H)
    (ep : Fin (2 ^ h)) (i : Fin v) (position : ℕ) :
    splicedChainValue hash pp guess
      (hash.chain pp (guess.epoch) (guess.chain) 0
        ((guess.position).val + 1)
        (starts (guess.epoch) (guess.chain))) starts ep i position =
      hash.chain pp ep i 0 position (starts ep i) := by
  unfold splicedChainValue
  split_ifs with htarget hbefore
  · rfl
  · rcases htarget with ⟨hepoch, hchain⟩
    subst ep
    subst i
    have hle : (guess.position).val + 1 ≤ position := by omega
    simpa [Nat.add_sub_of_le hle] using
      (hash.chain_add pp (guess.epoch) (guess.chain) 0
        ((guess.position).val + 1)
        (position - ((guess.position).val + 1))
        (starts (guess.epoch) (guess.chain))).symm
  · rfl

/-- Advancing a splice by one chain step leaves every later prefix unchanged when the later
answer is the hash of the earlier answer. -/
private theorem splicedChainValue_advance
    (hash : HashInstance PP T X H h w v) (pp : PP)
    (guess₁ guess₂ : Guess h w v) (answer : H)
    (starts : Fin (2 ^ h) → Fin v → H) (ep : Fin (2 ^ h)) (i : Fin v) (position : ℕ)
    (hepoch : guess₁.epoch = guess₂.epoch)
    (hchain : guess₁.chain = guess₂.chain)
    (hnext : (guess₂.position).val = (guess₁.position).val + 1)
    (hlate : (guess₂.position).val + 1 ≤ position) :
    splicedChainValue hash pp guess₁ answer starts ep i position =
      splicedChainValue hash pp guess₂
        (hash.chain pp (guess₁.epoch) (guess₁.chain)
          ((guess₁.position).val + 1) 1 answer) starts ep i position := by
  unfold splicedChainValue
  by_cases htarget : ep = guess₁.epoch ∧ i = guess₁.chain
  · have htarget₂ : ep = guess₂.epoch ∧ i = guess₂.chain := by
      simpa only [← hepoch, ← hchain] using htarget
    simp only [htarget]
    have hlate₁ : ¬position < (guess₁.position).val + 1 := by omega
    have hlate₂ : ¬position < (guess₂.position).val + 1 := by omega
    simp only [hlate₁, hlate₂, ↓reduceIte]
    rcases htarget with ⟨rfl, rfl⟩
    have hcount : position - ((guess₁.position).val + 1) =
        1 + (position - ((guess₂.position).val + 1)) := by omega
    rw [hcount, hash.chain_add]
    simp [hnext, hepoch, hchain]
  · have htarget₂ : ¬(ep = guess₂.epoch ∧ i = guess₂.chain) := by
      simpa only [← hepoch, ← hchain] using htarget
    simp [htarget, htarget₂]

/-- The endpoints of the spliced chains. -/
def splicedEndpoints (hash : HashInstance PP T X H h w v) (pp : PP)
    (guess : Guess h w v) (answer : H) (starts : Fin (2 ^ h) → Fin v → H) :
    Fin (2 ^ h) → Fin v → H := fun ep i =>
  splicedChainValue hash pp guess answer starts ep i (2 ^ w - 1)

/-- Spliced with the honest answer, the chain's own value after the guessed step, the endpoints are
the key's endpoints. -/
private theorem splicedEndpoints_honest
    (hash : HashInstance PP T X H h w v) (pp : PP)
    (guess : Guess h w v) (starts : Fin (2 ^ h) → Fin v → H) :
    splicedEndpoints hash pp guess
      (hash.chain pp (guess.epoch) (guess.chain) 0
        ((guess.position).val + 1)
        (starts (guess.epoch) (guess.chain))) starts =
      GXMSS.endpoints hash pp starts := by
  funext ep i
  exact splicedChainValue_honest hash pp guess starts ep i _

/-- Splicing with `answer` at a step gives the same endpoints as splicing with the hash of `answer`
at the next step of the same chain. -/
theorem splicedEndpoints_advance
    (hash : HashInstance PP T X H h w v) (pp : PP)
    (guess₁ guess₂ : Guess h w v) (answer : H)
    (starts : Fin (2 ^ h) → Fin v → H)
    (hepoch : guess₁.epoch = guess₂.epoch)
    (hchain : guess₁.chain = guess₂.chain)
    (hnext : (guess₂.position).val = (guess₁.position).val + 1) :
    splicedEndpoints hash pp guess₁ answer starts =
      splicedEndpoints hash pp guess₂
        (hash.chain pp (guess₁.epoch) (guess₁.chain)
          ((guess₁.position).val + 1) 1 answer) starts := by
  funext ep i
  apply splicedChainValue_advance hash pp guess₁ guess₂ answer starts ep i
    (2 ^ w - 1) hepoch hchain hnext
  exact (guess₂.position).isLt

/-- When the guessed step is the chain's last, the guessed chain's endpoint is the answer. -/
private theorem splicedEndpoints_guess_final
    (hash : HashInstance PP T X H h w v) (pp : PP)
    (guess : Guess h w v) (answer : H) (starts : Fin (2 ^ h) → Fin v → H)
    (hfinal : (guess.position).val + 1 = 2 ^ w - 1) :
    splicedEndpoints hash pp guess answer starts
      (guess.epoch) (guess.chain) = answer := by
  rcases guess with ⟨ep, i, pos⟩
  dsimp [Guess.epoch, Guess.chain, Guess.position] at hfinal ⊢
  simp [splicedEndpoints, splicedChainValue, Guess.epoch, Guess.chain,
    Guess.position, hfinal]

/-- What a chain splice needs from a scheme besides its chains: the epochs at which it signs,
and its root and authentication paths as functions of the endpoints. -/
structure ChainSimulationContext (PP H : Type) (h v : ℕ) where
  /-- Whether the scheme signs at an epoch. -/
  activity : Fin (2 ^ h) → Bool
  /-- The root of the tree with the given endpoints. -/
  root : PP → (Fin (2 ^ h) → Fin v → H) → H
  /-- The authentication path of an epoch in the tree with the given endpoints. -/
  path : PP → (Fin (2 ^ h) → Fin v → H) → Fin (2 ^ h) → Fin h → H

/-- The signature at epoch `ep` for the codeword and randomizer `wr`: the spliced chain values at
the codeword's digits, and the context's authentication path for `endpoints`. -/
def contextSplicedSignatureOfWord (hash : HashInstance PP T X H h w v)
    (ctx : ChainSimulationContext PP H h v) (pp : PP)
    (guess : Guess h w v) (answer : H) (starts : Fin (2 ^ h) → Fin v → H)
    (endpoints : Fin (2 ^ h) → Fin v → H) (ep : Fin (2 ^ h)) (wr : Codeword v (2 ^ w) × R) :
    GXMSS.Signature R H h v :=
  ⟨wr.2, fun i => splicedChainValue hash pp guess answer starts ep i (wr.1 i),
    ctx.path pp endpoints ep⟩

/-- The spliced signature retains the encoding's randomizer. -/
@[simp] theorem contextSplicedSignatureOfWord_randomizer
    (hash : HashInstance PP T X H h w v) (ctx : ChainSimulationContext PP H h v) (pp : PP)
    (guess : Guess h w v) (answer : H) (starts endpoints : Fin (2 ^ h) → Fin v → H)
    (ep : Fin (2 ^ h)) (wr : Codeword v (2 ^ w) × R) :
    (contextSplicedSignatureOfWord hash ctx pp guess answer starts endpoints ep wr).randomizer =
      wr.2 := by
  simp [contextSplicedSignatureOfWord]

/-- The same for a signature, at a codeword whose digit on the guessed chain lies past the next
step. -/
theorem contextSplicedSignatureOfWord_advance
    (hash : HashInstance PP T X H h w v) (ctx : ChainSimulationContext PP H h v) (pp : PP)
    (guess₁ guess₂ : Guess h w v) (answer : H)
    (starts : Fin (2 ^ h) → Fin v → H) (ep : Fin (2 ^ h))
    (wr : Codeword v (2 ^ w) × R)
    (hepoch : guess₁.epoch = guess₂.epoch)
    (hchain : guess₁.chain = guess₂.chain)
    (hnext : (guess₂.position).val = (guess₁.position).val + 1)
    (hword : ep = guess₁.epoch →
      (guess₂.position).val + 1 ≤ (wr.1 (guess₁.chain)).val) :
    contextSplicedSignatureOfWord hash ctx pp guess₁ answer starts
      (splicedEndpoints hash pp guess₁ answer starts) ep wr =
    contextSplicedSignatureOfWord hash ctx pp guess₂
      (hash.chain pp (guess₁.epoch) (guess₁.chain)
        ((guess₁.position).val + 1) 1 answer) starts
      (splicedEndpoints hash pp guess₂
        (hash.chain pp (guess₁.epoch) (guess₁.chain)
          ((guess₁.position).val + 1) 1 answer) starts) ep wr := by
  have hend := splicedEndpoints_advance hash pp guess₁ guess₂ answer starts
    hepoch hchain hnext
  have hots : (fun i => splicedChainValue hash pp guess₁ answer starts ep i (wr.1 i)) =
      (fun i => splicedChainValue hash pp guess₂
        (hash.chain pp (guess₁.epoch) (guess₁.chain)
          ((guess₁.position).val + 1) 1 answer) starts ep i (wr.1 i)) := by
    funext i
    by_cases htarget : ep = guess₁.epoch ∧ i = guess₁.chain
    · have hi : (guess₂.position).val + 1 ≤ (wr.1 i).val := by
        simpa only [htarget.2] using hword htarget.1
      exact splicedChainValue_advance hash pp guess₁ guess₂ answer starts ep i
        (wr.1 i).val hepoch hchain hnext hi
    · have htarget₂ : ¬(ep = guess₂.epoch ∧ i = guess₂.chain) := by
        simpa only [← hepoch, ← hchain] using htarget
      simp [splicedChainValue, htarget, htarget₂]
  simp only [contextSplicedSignatureOfWord, hots, hend]

/-- At a codeword whose digit on the guessed chain is the step after the guess, the signature's
value on that chain is the answer. -/
private theorem contextSplicedSignatureOfWord_guess_succ
    (hash : HashInstance PP T X H h w v) (ctx : ChainSimulationContext PP H h v) (pp : PP)
    (guess : Guess h w v) (answer : H) (starts endpoints : Fin (2 ^ h) → Fin v → H)
    (ep : Fin (2 ^ h)) (wr : Codeword v (2 ^ w) × R)
    (hepoch : ep = guess.epoch)
    (hword : (wr.1 (guess.chain)).val = (guess.position).val + 1) :
    (contextSplicedSignatureOfWord hash ctx pp guess answer starts endpoints ep wr).ots
      (guess.chain) = answer := by
  subst ep
  rcases guess with ⟨ep, i, pos⟩
  dsimp [Guess.epoch, Guess.chain, Guess.position] at hword ⊢
  simp [contextSplicedSignatureOfWord, splicedChainValue, Guess.epoch, Guess.chain,
    Guess.position, hword]

/-- The outcome of a spliced run: the public key and the secret material it was built from, the
forgery and the signing history. -/
structure ChainSpliceResult (PP H M R : Type) (h v : ℕ) where
  /-- Public key given to the source adversary. -/
  pk : GXMSS.PublicKey PP H
  /-- Generated secret material retained only for internal game reasoning. -/
  sk : GXMSS.SecretKey PP H h v
  /-- Epoch, message and signature returned as the candidate forgery. -/
  forgery : SyncSignatureAlg.Forgery (Fin (2 ^ h)) M (GXMSS.Signature R H h v)
  /-- First signing-request record at each epoch, including returned failure. -/
  history : SyncSignatureAlg.History (Fin (2 ^ h)) M (GXMSS.Signature R H h v)

private def contextSplicedSuccessfulHistoryEncodes
    (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (ctx : ChainSimulationContext PP H h v) (pp : PP) (guess : Guess h w v) (answer : H)
    (starts endpoints : Fin (2 ^ h) → Fin v → H)
    (history : SyncSignatureAlg.History (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v)) : Prop :=
  ∀ ep msg sig, history ep = some (msg, some sig) →
    ∃ wr, sig = contextSplicedSignatureOfWord hash ctx pp guess answer starts endpoints ep wr ∧
      enc.encode pp msg wr.2 ep = some wr.1
/-- The signing callback of a spliced run: at an epoch where the context signs, encode the
message with up to `K` attempts and sign the codeword with `contextSplicedSignatureOfWord`;
elsewhere return `none` without sampling. -/
private def contextSplicedSign [SampleableType R]
    (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K : ℕ)
    (ctx : ChainSimulationContext PP H h v) (pp : PP)
    (guess : Guess h w v) (answer : H) (starts endpoints : Fin (2 ^ h) → Fin v → H)
    (ep : Fin (2 ^ h)) (msg : M) : ProbComp (Option (GXMSS.Signature R H h v)) :=
  if ctx.activity ep then
    (fun wr => wr.map
      (contextSplicedSignatureOfWord hash ctx pp guess answer starts endpoints ep)) <$>
      enc.retry ($ᵗ R) pp msg ep K
  else pure none

/-- The signing oracle of a spliced run: `signingKernelOracle` with `contextSplicedSign`. -/
def contextSplicedSigningOracle [SampleableType R]
    (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K : ℕ)
    (ctx : ChainSimulationContext PP H h v) (pp : PP)
    (guess : Guess h w v) (answer : H) (starts endpoints : Fin (2 ^ h) → Fin v → H) :=
  signingKernelOracle (contextSplicedSign hash enc K ctx pp guess answer starts endpoints)

/-- A repeat leaves the first record intact. A fresh request records its message and answer;
at an active epoch it first draws the encoding randomizers. -/
theorem contextSplicedSigningOracle_apply [SampleableType R]
    (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K : ℕ)
    (ctx : ChainSimulationContext PP H h v) (pp : PP)
    (guess : Guess h w v) (answer : H) (starts endpoints : Fin (2 ^ h) → Fin v → H)
    (q : Fin (2 ^ h) × M) (history : History (Fin (2 ^ h)) M (GXMSS.Signature R H h v)) :
    contextSplicedSigningOracle hash enc K ctx pp guess answer starts endpoints q history =
      match history q.1 with
      | some _ => pure (none, history)
      | none =>
        if ctx.activity q.1 then do
          let wr ← enc.retry ($ᵗ R) pp q.2 q.1 K
          let signature := wr.map
            (contextSplicedSignatureOfWord hash ctx pp guess answer starts endpoints q.1)
          pure (signature, Function.update history q.1 (some (q.2, signature)))
        else pure (none, Function.update history q.1 (some (q.2, none))) := by
  cases hused : history q.1 with
  | none =>
    cases hactive : ctx.activity q.1 <;>
      simp [contextSplicedSigningOracle, signingKernelOracle, contextSplicedSign,
        record, hused, hactive, map_eq_bind_pure_comp, bind_assoc]
  | some entry => simp [contextSplicedSigningOracle, signingKernelOracle, hused]

private theorem contextSplicedSign_full [SampleableType R]
    (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K : ℕ)
    (ctx : ChainSimulationContext PP H h v) (pp : PP)
    (guess : Guess h w v) (answer : H) (starts endpoints : Fin (2 ^ h) → Fin v → H)
    (ep : Fin (2 ^ h)) (msg : M) (sig : GXMSS.Signature R H h v)
    (hs : some sig ∈ support
      (contextSplicedSign hash enc K ctx pp guess answer starts endpoints ep msg)) :
    ∃ wr, sig = contextSplicedSignatureOfWord hash ctx pp guess answer starts endpoints ep wr ∧
      enc.encode pp msg wr.2 ep = some wr.1 := by
  unfold contextSplicedSign at hs
  split at hs
  · simp only [support_map, Set.mem_image] at hs
    obtain ⟨answer, hanswer, heq⟩ := hs
    cases answer with
    | none => simp at heq
    | some wr =>
      refine ⟨wr, ?_, IncomparableEncoding.Retry.encode_eq_some_of_mem_retry enc
        ($ᵗ R) pp msg ep K wr.1 wr.2 hanswer⟩
      simpa using heq.symm
  · simp at hs

private theorem contextSplicedSigningOracle_preserves_successfulHistoryEncodes
    [SampleableType R]
    (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K : ℕ)
    (ctx : ChainSimulationContext PP H h v) (pp : PP) (guess : Guess h w v) (answer : H)
    (starts endpoints : Fin (2 ^ h) → Fin v → H) (q : Fin (2 ^ h) × M)
    (history : History (Fin (2 ^ h)) M (GXMSS.Signature R H h v))
    (hinv : contextSplicedSuccessfulHistoryEncodes hash enc ctx pp guess answer starts
      endpoints history)
    (out : Option (GXMSS.Signature R H h v) × History (Fin (2 ^ h)) M (GXMSS.Signature R H h v))
    (hout : out ∈ support
      ((contextSplicedSigningOracle hash enc K ctx pp guess answer starts endpoints q).run
        history)) :
    contextSplicedSuccessfulHistoryEncodes hash enc ctx pp guess answer starts endpoints out.2 :=
  signingKernelOracle_preserves_successfulHistorySatisfies _ _
    (contextSplicedSign_full hash enc K ctx pp guess answer starts endpoints)
    q history hinv out hout

/-- Run the adversary against the spliced key: its public key has the context's root of the
spliced endpoints, and signing queries are answered by `contextSplicedSign`. -/
def runContextSpliced [SampleableType R]
    (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K : ℕ)
    (ctx : ChainSimulationContext PP H h v)
    (adv : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v)) (pp : PP) (guess : Guess h w v)
    (answer : H) (starts : Fin (2 ^ h) → Fin v → H) :
    ProbComp (ChainSpliceResult PP H M R h v) := do
  let endpoints := splicedEndpoints hash pp guess answer starts
  let pk : GXMSS.PublicKey PP H := ⟨ctx.root pp endpoints, pp⟩
  let sk : GXMSS.SecretKey PP H h v := ⟨pp, starts, endpoints⟩
  let (forgery, history) ← runWithSigningKernel
    (contextSplicedSign hash enc K ctx pp guess answer starts endpoints)
    (adv.forge pk) emptyHistory
  pure ⟨pk, sk, forgery, history⟩

/-- Every successful signing record of a spliced run holds the spliced signature of a codeword
that the encoding emits for its message, with the signature's randomizer. -/
private theorem runContextSpliced_successful_record_signature [SampleableType R]
    (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K : ℕ)
    (ctx : ChainSimulationContext PP H h v)
    (adv : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v)) (pp : PP) (guess : Guess h w v)
    (answer : H) (starts : Fin (2 ^ h) → Fin v → H) (out : ChainSpliceResult PP H M R h v)
    (hout : out ∈ support (runContextSpliced hash enc K ctx adv pp guess answer starts))
    (ep : Fin (2 ^ h)) (msg : M) (sig : GXMSS.Signature R H h v)
    (hrecord : out.history ep = some (msg, some sig)) :
    ∃ wr, sig = contextSplicedSignatureOfWord hash ctx pp guess answer starts
        (splicedEndpoints hash pp guess answer starts) ep wr ∧
      enc.encode pp msg wr.2 ep = some wr.1 := by
  unfold runContextSpliced at hout
  rw [mem_support_bind_iff] at hout
  obtain ⟨⟨forgery, history⟩, hrun, hreturn⟩ := hout
  simp only [support_pure, Set.mem_singleton_iff] at hreturn
  subst out
  exact runWithSigningKernel_preserves_successfulHistorySatisfies _ _
    (contextSplicedSign_full hash enc K ctx pp guess answer starts _)
    (adv.forge _) emptyHistory (successfulHistorySatisfies_empty _) _ hrun ep msg sig hrecord

end GXMSS.Reductions

namespace GXMSS.Interval.Reductions
open OracleComp OracleSpec GXMSS.IntervalMerkle GXMSS.Reductions SyncSignatureAlg
    IncomparableEncoding
variable {PP T X H M R : Type} {h w v : ℕ}

/-- The context of interval generalized XMSS with fillers `fillers`: it signs at the active epochs,
and its root and paths are those of the tree with fillers. -/
def intervalChainContext (P : HashInstance PP T X H h w v) (I : NonemptyInterval (Fin (2 ^ h)))
    (fillers : Fillers I H) : ChainSimulationContext PP H h v :=
  ⟨fun ep => decide (ep ∈ I),
    fun pp endpoints => GXMSS.IntervalMerkle.root P I pp endpoints fillers,
    fun pp endpoints ep => GXMSS.IntervalMerkle.authPath P I pp endpoints fillers ep⟩

/-- `contextSplicedSignatureOfWord` at the context of interval generalized XMSS. -/
private def intervalSplicedSignatureOfWord (P : HashInstance PP T X H h w v)
    (I : NonemptyInterval (Fin (2 ^ h)))
    (pp : PP) (guess : Guess h w v) (response : H) (starts : Fin (2 ^ h) → Fin v → H)
    (endpoints : Fin (2 ^ h) → Fin v → H) (fillers : Fillers I H) (ep : Fin (2 ^ h))
    (wr : Codeword v (2 ^ w) × R) : GXMSS.Signature R H h v :=
  contextSplicedSignatureOfWord P (intervalChainContext P I fillers) pp guess response
    starts endpoints ep wr

/-- `contextSplicedSign` at the context of interval generalized XMSS. -/
private def intervalSplicedSign [SampleableType R]
    (P : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K : ℕ)
    (I : NonemptyInterval (Fin (2 ^ h)))
    (pp : PP) (guess : Guess h w v) (response : H) (starts endpoints : Fin (2 ^ h) → Fin v → H)
    (fillers : Fillers I H) :=
  contextSplicedSign P enc K (intervalChainContext P I fillers)
    pp guess response starts endpoints

private def intervalSplicedSigningOracle [SampleableType R]
    (P : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K : ℕ)
    (I : NonemptyInterval (Fin (2 ^ h)))
    (pp : PP) (guess : Guess h w v) (response : H) (starts endpoints : Fin (2 ^ h) → Fin v → H)
    (fillers : Fillers I H) :=
  signingKernelOracle (intervalSplicedSign P enc K I pp guess response starts endpoints fillers)

private theorem intervalSplicedSigningOracle_eq_context [SampleableType R]
    (P : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K : ℕ)
    (I : NonemptyInterval (Fin (2 ^ h)))
    (pp : PP) (guess : Guess h w v) (response : H) (starts endpoints : Fin (2 ^ h) → Fin v → H)
    (fillers : Fillers I H) :
    intervalSplicedSigningOracle P enc K I pp guess response starts endpoints fillers =
      contextSplicedSigningOracle P enc K (intervalChainContext P I fillers)
        pp guess response starts endpoints := rfl

/-- The adversary's interaction with interval generalized XMSS whose chains are spliced at `guess`
with `response`: the public key has the root of the tree with the spliced endpoints and the
fillers, and signing queries are answered by `intervalSplicedSign`. -/
noncomputable def chainSpliceView [SampleableType R]
    (P : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K : ℕ)
    (I : NonemptyInterval (Fin (2 ^ h)))
    (A : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v)) (pp : PP) (guess : Guess h w v)
    (response : H) (starts : Fin (2 ^ h) → Fin v → H) (fillers : Fillers I H) :
    ProbComp (ExperimentResult (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v)) := do
  let endpoints := splicedEndpoints P pp guess response starts
  let pk : GXMSS.PublicKey PP H := ⟨GXMSS.IntervalMerkle.root P I pp endpoints fillers, pp⟩
  let (forgery, history) ← runWithSigningKernel
    (intervalSplicedSign P enc K I pp guess response starts endpoints fillers)
    (A.forge pk) emptyHistory
  pure (pk, forgery, history)

private theorem chainSpliceView_eq_context [SampleableType R]
    (P : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K : ℕ)
    (I : NonemptyInterval (Fin (2 ^ h)))
    (A : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v)) (pp : PP) (guess : Guess h w v)
    (response : H) (starts : Fin (2 ^ h) → Fin v → H) (fillers : Fillers I H) :
    chainSpliceView P enc K I A pp guess response starts fillers =
      (fun result : ChainSpliceResult PP H M R h v =>
        ((result.pk, result.forgery, result.history) : ExperimentResult
          (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M (GXMSS.Signature R H h v))) <$>
      runContextSpliced P enc K (intervalChainContext P I fillers) A pp guess response starts := by
  simp only [chainSpliceView, runContextSpliced, intervalSplicedSign,
    intervalChainContext, map_bind, map_pure]

private theorem intervalSplicedSigningOracle_used [SampleableType R]
    (P : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K : ℕ)
    (I : NonemptyInterval (Fin (2 ^ h)))
    (pp : PP) (guess : Guess h w v) (response : H) (starts endpoints : Fin (2 ^ h) → Fin v → H)
    (fillers : Fillers I H) (history : History (Fin (2 ^ h)) M (GXMSS.Signature R H h v))
    (ep : Fin (2 ^ h)) (msg first : M) (signature : Option (GXMSS.Signature R H h v))
    (hused : history ep = some (first, signature)) :
    intervalSplicedSigningOracle P enc K I pp guess response starts endpoints fillers
      (ep, msg) history = pure (none, history) := by
  exact signingKernelOracle_used _ history ep msg first signature hused

private theorem intervalSplicedSigningOracle_inactive [SampleableType R]
    (P : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K : ℕ)
    (I : NonemptyInterval (Fin (2 ^ h)))
    (pp : PP) (guess : Guess h w v) (response : H) (starts endpoints : Fin (2 ^ h) → Fin v → H)
    (fillers : Fillers I H) (history : History (Fin (2 ^ h)) M (GXMSS.Signature R H h v))
    (ep : Fin (2 ^ h)) (msg : M) (hfresh : history ep = none) (hinactive : ep ∉ I) :
    intervalSplicedSigningOracle P enc K I pp guess response starts endpoints fillers
      (ep, msg) history = pure (none, Function.update history ep (some (msg, none))) := by
  unfold intervalSplicedSigningOracle
  rw [signingKernelOracle_unused _ _ _ _ hfresh]
  simp [intervalSplicedSign, contextSplicedSign, intervalChainContext, hinactive]
  rfl

private theorem intervalSplicedSigningOracle_active [SampleableType R]
    (P : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K : ℕ)
    (I : NonemptyInterval (Fin (2 ^ h)))
    (pp : PP) (guess : Guess h w v) (response : H) (starts endpoints : Fin (2 ^ h) → Fin v → H)
    (fillers : Fillers I H) (history : History (Fin (2 ^ h)) M (GXMSS.Signature R H h v))
    (ep : Fin (2 ^ h)) (msg : M) (hfresh : history ep = none) (hactive : ep ∈ I) :
    intervalSplicedSigningOracle P enc K I pp guess response starts endpoints fillers
      (ep, msg) history = (do
        let wr ← enc.retry ($ᵗ R) pp msg ep K
        let signature := wr.map
          (intervalSplicedSignatureOfWord P I pp guess response starts endpoints fillers ep)
        pure (signature, Function.update history ep (some (msg, signature)))) := by
  unfold intervalSplicedSigningOracle
  rw [signingKernelOracle_unused _ _ _ _ hfresh]
  simp [intervalSplicedSign, contextSplicedSign, intervalChainContext, hactive, monad_norm]
  rfl

private theorem intervalSplicedSigningOracle_zero [SampleableType R]
    (P : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (I : NonemptyInterval (Fin (2 ^ h)))
    (pp : PP) (guess : Guess h w v) (response : H) (starts endpoints : Fin (2 ^ h) → Fin v → H)
    (fillers : Fillers I H) (history : History (Fin (2 ^ h)) M (GXMSS.Signature R H h v))
    (ep : Fin (2 ^ h)) (msg : M) (hfresh : history ep = none) :
    intervalSplicedSigningOracle P enc 0 I pp guess response starts endpoints fillers
      (ep, msg) history = pure (none, Function.update history ep (some (msg, none))) := by
  unfold intervalSplicedSigningOracle
  rw [signingKernelOracle_unused _ _ _ _ hfresh]
  by_cases hactive : ep ∈ I <;>
    simp [intervalSplicedSign, contextSplicedSign, intervalChainContext, hactive,
      IncomparableEncoding.retry] <;> rfl

private theorem intervalSplicedSignatureOfWord_honest
    (P : HashInstance PP T X H h w v) (I : NonemptyInterval (Fin (2 ^ h))) (pp : PP)
    (guess : Guess h w v) (starts : Fin (2 ^ h) → Fin v → H) (fillers : Fillers I H)
    (ep : Fin (2 ^ h)) (wr : Codeword v (2 ^ w) × R) :
    intervalSplicedSignatureOfWord P I pp guess
      (P.chain pp (guess.epoch) (guess.chain) 0
        ((guess.position).val + 1) (starts (guess.epoch) (guess.chain)))
      starts (GXMSS.endpoints P pp starts) fillers ep wr =
    GXMSS.Interval.signatureOfWord P I
      ⟨⟨pp, starts, GXMSS.endpoints P pp starts⟩, fillers⟩ ep wr := by
  have hots : (fun i => splicedChainValue P pp guess
      (P.chain pp (guess.epoch) (guess.chain) 0
        ((guess.position).val + 1) (starts (guess.epoch) (guess.chain)))
      starts ep i (wr.1 i)) = (fun i => P.chain pp ep i 0 (wr.1 i) (starts ep i)) := by
    funext i
    exact splicedChainValue_honest P pp guess starts ep i _
  simp only [intervalSplicedSignatureOfWord, contextSplicedSignatureOfWord, intervalChainContext,
    GXMSS.Interval.signatureOfWord,
    GXMSS.signatureOfWord, hots]

/-- With the honest answer and the key's endpoints, the spliced signing callback is the signing
algorithm of interval generalized XMSS. -/
private theorem intervalSplicedSign_honest
    [SampleableType R]
    (P : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K : ℕ)
    (I : NonemptyInterval (Fin (2 ^ h)))
    (pp : PP) (guess : Guess h w v) (starts : Fin (2 ^ h) → Fin v → H)
    (fillers : Fillers I H) :
    intervalSplicedSign P enc K I pp guess
      (P.chain pp (guess.epoch) (guess.chain) 0
        ((guess.position).val + 1) (starts (guess.epoch) (guess.chain)))
      starts (GXMSS.endpoints P pp starts) fillers =
    intervalSign P enc K I
      ⟨⟨pp, starts, GXMSS.endpoints P pp starts⟩, fillers⟩  := by
  funext ep msg
  have hsig : (contextSplicedSignatureOfWord (R := R) P (intervalChainContext P I fillers) pp guess
      (P.chain pp (guess.epoch) (guess.chain) 0
        ((guess.position).val + 1) (starts (guess.epoch) (guess.chain)))
      starts (GXMSS.endpoints P pp starts) ep) =
      GXMSS.Interval.signatureOfWord P I
        ⟨⟨pp, starts, GXMSS.endpoints P pp starts⟩, fillers⟩ ep := by
    funext wr
    exact intervalSplicedSignatureOfWord_honest P I pp guess starts fillers ep wr
  dsimp only [intervalSplicedSign, contextSplicedSign]
  rw [hsig]
  simp only [intervalChainContext, intervalSign, decide_eq_true_eq]

private theorem intervalSplicedSigningOracle_honest
    [SampleableType H] [SampleableType R] [DecidableEq H]
    (P : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K : ℕ)
    (I : NonemptyInterval (Fin (2 ^ h)))
    (pp : PP) (guess : Guess h w v) (starts : Fin (2 ^ h) → Fin v → H)
    (fillers : Fillers I H) :
    intervalSplicedSigningOracle P enc K I pp guess
      (P.chain pp (guess.epoch) (guess.chain) 0
        ((guess.position).val + 1) (starts (guess.epoch) (guess.chain)))
      starts (GXMSS.endpoints P pp starts) fillers =
    signingOracle (intervalScheme P enc K I)
      ⟨⟨pp, starts, GXMSS.endpoints P pp starts⟩, fillers⟩  := by
  exact congrArg signingKernelOracle (intervalSplicedSign_honest P enc K I pp guess starts fillers)

/-- With the honest answer, the spliced interaction is the ordinary interaction with the key built
from `starts` and `fillers`. -/
theorem chainSpliceView_honest [SampleableType H] [SampleableType R] [DecidableEq H]
    (P : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K : ℕ)
    (I : NonemptyInterval (Fin (2 ^ h)))
    (A : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v))
    (pp : PP) (guess : Guess h w v) (starts : Fin (2 ^ h) → Fin v → H) (fillers : Fillers I H) :
    let (epoch, chain, position) := guess
    chainSpliceView P enc K I A pp guess
      (P.chain pp epoch chain 0 (position.val + 1) (starts epoch chain)) starts fillers =
        GXMSS.Interval.viewFromKeys P enc K I A pp starts fillers := by
  rcases guess with ⟨epoch, chain, position⟩
  have hend := splicedEndpoints_honest P pp (epoch, chain, position) starts
  have hkernel := intervalSplicedSign_honest P enc K I pp
    (epoch, chain, position) starts fillers
  simp only [Guess.epoch, Guess.chain, Guess.position] at hend hkernel
  simp only [chainSpliceView, hend, hkernel, GXMSS.Interval.viewFromKeys,
    SyncSignatureAlg.interactionWithKeys, intervalKeys_eq, keys]
  rfl

/-- Every successful record in a replacement interaction retains its exact retry witness. -/
private theorem chainSpliceView_successful_record_signature
     [SampleableType R]
    (P : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K : ℕ)
    (I : NonemptyInterval (Fin (2 ^ h)))
    (A : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v)) (pp : PP) (guess : Guess h w v)
    (response : H) (starts : Fin (2 ^ h) → Fin v → H) (fillers : Fillers I H)
    (out : ExperimentResult (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M (GXMSS.Signature R H h v))
    (hout : out ∈ support (chainSpliceView P enc K I A pp guess response starts fillers))
    (ep : Fin (2 ^ h)) (msg : M) (sig : GXMSS.Signature R H h v)
    (hrecord : let (_, _, history) := out; history ep = some (msg, some sig)) :
    ∃ wr, sig = intervalSplicedSignatureOfWord P I pp guess response starts
        (splicedEndpoints P pp guess response starts) fillers ep wr ∧
      enc.encode pp msg wr.2 ep = some wr.1 := by
  classical
  rw [chainSpliceView_eq_context] at hout
  change out ∈ MonadAttach.support
    ((fun result : ChainSpliceResult PP H M R h v =>
      (result.pk, result.forgery, result.history)) <$>
      runContextSpliced P enc K (intervalChainContext P I fillers) A pp guess response starts)
    at hout
  simp only [MonadAttach.support_map, Set.mem_image] at hout
  obtain ⟨result, hresult, rfl⟩ := hout
  obtain ⟨wr, hsig, hvalue⟩ := runContextSpliced_successful_record_signature P enc K
    (intervalChainContext P I fillers) A pp guess response starts result hresult ep msg sig hrecord
  exact ⟨wr, hsig, hvalue⟩

private theorem exists_signatureOfWord_of_mem_support_intervalSign [SampleableType R]
    (P : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K : ℕ)
    (I : NonemptyInterval (Fin (2 ^ h)))
    (sk : IntervalSecretKey PP H h v I) (ep : Fin (2 ^ h)) (msg : M)
    (sig : GXMSS.Signature R H h v)
    (hs : some sig ∈ support (intervalSign P enc K I sk ep msg)) :
    ∃ wr, sig = GXMSS.Interval.signatureOfWord P I sk ep wr ∧
      enc.encode sk.complete.seed msg wr.2 ep = some wr.1 := by
  unfold intervalSign at hs
  split at hs
  · simp only [support_map, Set.mem_image] at hs
    obtain ⟨answer, hanswer, heq⟩ := hs
    cases answer with
    | none => simp at heq
    | some wr =>
      refine ⟨wr, ?_, IncomparableEncoding.Retry.encode_eq_some_of_mem_retry enc
        ($ᵗ R) sk.complete.seed msg ep K wr.1 wr.2 hanswer⟩
      simpa using heq.symm
  · simp at hs

/-- Every successful signing record of the interaction with interval generalized XMSS holds the
scheme's signature of a codeword that the encoding emits for its message. -/
private theorem viewFromKeys_successful_record_signature
    [SampleableType H] [SampleableType R] [DecidableEq H]
    (P : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K : ℕ)
    (I : NonemptyInterval (Fin (2 ^ h)))
    (A : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v)) (pp : PP)
    (starts : Fin (2 ^ h) → Fin v → H) (fillers : Fillers I H)
    (out : ExperimentResult (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M (GXMSS.Signature R H h v))
    (hout : out ∈ support (GXMSS.Interval.viewFromKeys P enc K I A pp starts fillers))
    (ep : Fin (2 ^ h)) (msg : M) (sig : GXMSS.Signature R H h v)
    (hrecord : let (_, _, history) := out; history ep = some (msg, some sig)) :
    ∃ wr, sig = GXMSS.Interval.signatureOfWord P I
        (intervalKeys P I pp starts fillers).2 ep wr ∧
      enc.encode pp msg wr.2 ep = some wr.1 := by
  unfold GXMSS.Interval.viewFromKeys SyncSignatureAlg.interactionWithKeys at hout
  rw [mem_support_bind_iff] at hout
  obtain ⟨⟨forgery, history⟩, hrun, hreturn⟩ := hout
  simp only [MonadAttach.mem_support] at hreturn
  obtain rfl := LawfulMonadAttach.eq_of_canReturn_pure hreturn
  exact runWithSigningOracle_preserves_successfulHistorySatisfies
    (intervalScheme P enc K I) (intervalKeys P I pp starts fillers).2
    (fun ep msg sig => ∃ wr,
      sig = GXMSS.Interval.signatureOfWord P I (intervalKeys P I pp starts fillers).2
        ep wr ∧ enc.encode pp msg wr.2 ep = some wr.1)
    (exists_signatureOfWord_of_mem_support_intervalSign P enc K I
      (intervalKeys P I pp starts fillers).2)
    (A.forge _) emptyHistory (successfulHistorySatisfies_empty _) _ hrun ep msg sig hrecord

private theorem intervalSplicedSignatureOfWord_selected
    (P : HashInstance PP T X H h w v) (I : NonemptyInterval (Fin (2 ^ h))) (pp : PP)
    (guess : Guess h w v) (response : H) (starts endpoints : Fin (2 ^ h) → Fin v → H)
    (fillers : Fillers I H) (wr : Codeword v (2 ^ w) × R)
    (hword : (wr.1 (guess.chain)).val = (guess.position).val + 1) :
    let signature := intervalSplicedSignatureOfWord P I pp guess response starts endpoints
      fillers (guess.epoch) wr
    signature.ots (guess.chain) = response := by
  rcases guess with ⟨epoch, chain, position⟩
  dsimp only [Guess.epoch, Guess.chain, Guess.position] at hword ⊢
  simp [intervalSplicedSignatureOfWord, contextSplicedSignatureOfWord, splicedChainValue,
    Guess.epoch, Guess.chain, Guess.position, hword]

private theorem intervalSplicedEndpoints_terminal
    (P : HashInstance PP T X H h w v) (pp : PP)
    (guess : Guess h w v) (response : H) (starts : Fin (2 ^ h) → Fin v → H)
    (hfinal : (guess.position).val + 1 = 2 ^ w - 1) :
    splicedEndpoints P pp guess response starts (guess.epoch) (guess.chain) =
      response := splicedEndpoints_guess_final P pp guess response starts hfinal

end GXMSS.Interval.Reductions
