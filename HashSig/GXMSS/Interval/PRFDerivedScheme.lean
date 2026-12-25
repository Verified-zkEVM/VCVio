/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import HashSig.GXMSS.Interval.Scheme
public import HashSig.GXMSS.PRFDerivedScheme

/-!
# PRF-derived generalized XMSS with an active interval

The scheme `GXMSS.Interval.intervalScheme` with its chain starts, fillers and signing randomizers
derived from one key of a keyed function, and its public parameter sampled independently. Its
inputs are those of `GXMSS.PRFDerived.Query` and one more kind for the filler of each frontier
node. Chain starts are derived only at active epochs; inactive epochs reuse the starts of the
first active epoch. Only the active rows affect the public key and the signatures at active epochs
(`GXMSS.Interval.publicKey_eq_of_active_starts_eq`,
`GXMSS.Interval.signatureOfWord_eq_of_active_starts_eq`). Every signature that signing returns
verifies (`verify_of_run_output`), and at the full interval the scheme is
`GXMSS.PRFDerived.scheme` (`scheme_full`).
-/

public section

namespace GXMSS.Interval.PRFDerived

open IncomparableEncoding GXMSS GXMSS.IntervalMerkle VCVio.Algorithms

variable {Key PP T X H M R Response : Type} {h w v : ℕ}

/-- Complete-tree inputs together with the disjoint inactive-frontier family. -/
inductive Query (M : Type) (h v : ℕ) where
  /-- One of the two complete-tree query families. -/
  | complete (query : GXMSS.PRFDerived.Query M h v)
  /-- A maximal inactive subtree root at its raw tree coordinates. -/
  | filler (level : Fin (h + 1)) (index : Fin (2 ^ h))
  deriving DecidableEq

/-- A complete-tree chain-start coordinate in the extended domain. -/
@[match_pattern] abbrev Query.start (epoch : Fin (2 ^ h)) (chain : Fin v) :
    Query M h v := .complete (.start epoch chain)

/-- A complete-tree retry coordinate in the extended domain. -/
@[match_pattern] abbrev Query.retry (epoch : Fin (2 ^ h)) (message : M)
    (attempt : ℕ) : Query M h v := .complete (.retry epoch message attempt)

/-- A shared keyed evaluator on all three query families. -/
abbrev Evaluator (Key M Response : Type) (h v : ℕ) :=
  Key → Query M h v → Response

/-- Complete-tree response projections with an additional inactive-frontier digest. -/
structure Interpretation (H R Response : Type) extends
    toComplete : GXMSS.PRFDerived.Interpretation H R Response where
  /-- Interpret an inactive-frontier response as its committed digest. -/
  fillerDigest : Response → H

/-- The embedding of the complete-tree queries is injective. -/
theorem Query.complete_injective : Function.Injective
    (Query.complete : GXMSS.PRFDerived.Query M h v → Query M h v) :=
  fun _ _ hab => Query.complete.inj hab

/-- Evaluate exactly the active start coordinates and copy their deterministic extension. -/
@[expose] def starts (I : NonemptyInterval (Fin (2 ^ h)))
    (evaluate : Evaluator Key M Response h v)
    (p : Interpretation H R Response) (key : Key) :
    Fin (2 ^ h) → Fin v → H :=
  extendStarts I fun i chain => p.chainStart (evaluate key (.start (activeEpoch I i) chain))

/-- Each maximal inactive root uses its raw level/index query. -/
@[expose] def fillers (I : NonemptyInterval (Fin (2 ^ h)))
    (evaluate : Evaluator Key M Response h v)
    (p : Interpretation H R Response) (key : Key) : Fillers I H :=
  fun node => p.fillerDigest (evaluate key (.filler node.val.1 node.val.2))

/-- Transient material is recomputed from the retained evaluator key and public parameter. -/
@[expose] def transientCore (hash : HashInstance PP T X H h w v)
    (I : NonemptyInterval (Fin (2 ^ h)))
    (evaluate : Evaluator Key M Response h v) (p : Interpretation H R Response)
    (key : Key) (pp : PP) : IntervalSecretKey PP H h v I :=
  (intervalKeys hash I pp (starts I evaluate p key) (fillers I evaluate p key)).2

/-- Assemble the mixed root and retain only the evaluator key and the public parameter. -/
@[expose] def keys (hash : HashInstance PP T X H h w v) (I : NonemptyInterval (Fin (2 ^ h)))
    (evaluate : Evaluator Key M Response h v) (p : Interpretation H R Response)
    (key : Key) (pp : PP) : PublicKey PP H × (Key × PP) :=
  ((intervalKeys hash I pp (starts I evaluate p key) (fillers I evaluate p key)).1, (key, pp))

/-- The `K` randomizers derived for one epoch and message, in attempt order: those of the
complete-tree scheme for the evaluator restricted to the complete-tree queries. -/
@[expose] def retryRandomizers (K : ℕ) (evaluate : Evaluator Key M Response h v)
    (p : Interpretation H R Response) (key : Key)
    (ep : Fin (2 ^ h)) (msg : M) : List R :=
  GXMSS.PRFDerived.retryRandomizers K (fun k q => evaluate k (Query.complete q))
    p.toComplete key ep msg

/-- First-success signing over a list of randomizers: the interval signature of the first word
that encodes. -/
@[expose] def signResult (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (I : NonemptyInterval (Fin (2 ^ h))) (sk : IntervalSecretKey PP H h v I)
    (ep : Fin (2 ^ h)) (msg : M) (randomizers : List R) :
    FirstSuccess.Result R (Signature R H h v) :=
  (GXMSS.PRFDerived.retryResult enc sk.complete.seed msg ep randomizers).map
    (GXMSS.Interval.signatureOfWord hash I sk ep)

/-- One signing call. At an active epoch it derives `K` randomizers and runs `signResult` on
them; at an inactive epoch it is exhaustion with nothing consumed. -/
@[expose] def run (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (evaluate : Evaluator Key M Response h v) (p : Interpretation H R Response)
    (K : ℕ) (I : NonemptyInterval (Fin (2 ^ h))) (key : Key) (pp : PP) (ep : Fin (2 ^ h))
    (msg : M) : FirstSuccess.Result R (Signature R H h v) :=
  if ep ∈ I then
    signResult hash enc I (transientCore hash I evaluate p key pp) ep msg
      (retryRandomizers K evaluate p key ep msg)
  else .exhausted []

/-- Signing under the secret key `sk` returns the signature of `run`, or `none` when every attempt
failed or the epoch is inactive. It makes no random choice. -/
@[expose] def sign (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (evaluate : Evaluator Key M Response h v) (p : Interpretation H R Response)
    (K : ℕ) (I : NonemptyInterval (Fin (2 ^ h))) (sk : Key × PP) (ep : Fin (2 ^ h)) (msg : M) :
    ProbComp (Option (Signature R H h v)) :=
  pure (run hash enc evaluate p K I sk.1 sk.2 ep msg).output

/-- At an inactive epoch, `run` is exhaustion with nothing consumed. -/
theorem run_of_not_isActive (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (evaluate : Evaluator Key M Response h v) (p : Interpretation H R Response)
    (K : ℕ) (I : NonemptyInterval (Fin (2 ^ h))) (key : Key) (pp : PP) (ep : Fin (2 ^ h))
    (msg : M) (he : ep ∉ I) :
    run hash enc evaluate p K I key pp ep msg = .exhausted [] := by
  simp [run, he]

/-- At an inactive epoch, signing returns `none`. -/
theorem sign_of_not_isActive (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (evaluate : Evaluator Key M Response h v) (p : Interpretation H R Response)
    (K : ℕ) (I : NonemptyInterval (Fin (2 ^ h))) (sk : Key × PP) (ep : Fin (2 ^ h)) (msg : M)
    (he : ep ∉ I) :
    sign hash enc evaluate p K I sk ep msg = pure none := by
  simp [sign, run_of_not_isActive hash enc evaluate p K I sk.1 sk.2 ep msg he,
    FirstSuccess.Result.output]

/-- With a budget of zero, `run` is exhaustion with nothing consumed, at every epoch. -/
theorem run_zero (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (evaluate : Evaluator Key M Response h v) (p : Interpretation H R Response)
    (I : NonemptyInterval (Fin (2 ^ h))) (key : Key) (pp : PP) (ep : Fin (2 ^ h)) (msg : M) :
    run hash enc evaluate p 0 I key pp ep msg = .exhausted [] := by
  simp [run, retryRandomizers, GXMSS.PRFDerived.retryRandomizers, signResult,
    FirstSuccess.Result.map]

/-- A signature that `run` returns verifies under the public key of `keys`. -/
theorem verify_of_run_output [DecidableEq H] (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (evaluate : Evaluator Key M Response h v) (p : Interpretation H R Response)
    (K : ℕ) (I : NonemptyInterval (Fin (2 ^ h))) (key : Key) (pp : PP) (ep : Fin (2 ^ h))
    (msg : M) (signature : Signature R H h v)
    (hsig : (run hash enc evaluate p K I key pp ep msg).output = some signature) :
    GXMSS.verify hash enc (keys hash I evaluate p key pp).1 ep msg signature = true := by
  by_cases he : ep ∈ I
  · simp only [run, ite_eq_left he, signResult, FirstSuccess.Result.output_map,
      Option.map_eq_some_iff] at hsig
    obtain ⟨wr, hout, rfl⟩ := hsig
    have hword := GXMSS.PRFDerived.encode_of_retryResult_output enc _ msg ep _ wr hout
    have hc := intervalConsistent_intervalKeys hash I pp (starts I evaluate p key)
      (fillers I evaluate p key)
    exact GXMSS.Interval.verify_signatureOfWord_isActive hash enc I _ _ hc ep he msg wr hword
  · simp [run_of_not_isActive hash enc evaluate p K I key pp ep msg he,
      FirstSuccess.Result.output] at hsig

/-- PRF-derived generalized XMSS with active interval `I` as a synchronized signature scheme: key
generation samples a key of `prf` and, independently, a public parameter from the hash's seed
generator; the chain starts, fillers and randomizers are derived from `prf.eval` at that key. -/
@[expose] def scheme [DecidableEq H]
    (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (prf : PRFScheme Key (Query M h v) Response) (p : Interpretation H R Response)
    (K : ℕ) (I : NonemptyInterval (Fin (2 ^ h))) :
    SyncSignatureAlg ProbComp M (PublicKey PP H) (Key × PP) (Signature R H h v) (Fin (2 ^ h)) where
  keygen := do
    let key ← prf.keygen
    let pp ← (HashInstance.thf hash).seedGen
    pure (keys hash I prf.eval p key pp)
  sign := sign hash enc prf.eval p K I
  verify := GXMSS.verify hash enc

/-- The full interval evaluates every start at its original complete-tree coordinate. -/
theorem starts_full (evaluate : Evaluator Key M Response h v)
    (p : Interpretation H R Response) (key : Key) :
    starts ⊤ evaluate p key = GXMSS.PRFDerived.starts
      (fun k q => evaluate k (Query.complete q)) p.toComplete key := by
  funext ep chain
  unfold starts extendStarts
  rw [dite_eq_left (Epoch.isActive_full ep)]
  simp [activeEpoch, show (⊤ : NonemptyInterval (Fin (2 ^ h))).fst = 0 from rfl,
    GXMSS.PRFDerived.starts]

/-- At full range, the public root and the retained secret key are the complete scheme's. -/
theorem keys_full (hash : HashInstance PP T X H h w v)
    (evaluate : Evaluator Key M Response h v) (p : Interpretation H R Response)
    (key : Key) (pp : PP) : keys hash ⊤ evaluate p key pp =
      GXMSS.PRFDerived.keys hash (fun k q => evaluate k (Query.complete q)) p.toComplete key
        pp := by
  simp [keys, GXMSS.PRFDerived.keys, intervalKeys_eq, GXMSS.keys,
    GXMSS.IntervalMerkle.root_full, starts_full]

/-- At the full interval, `signResult` is the complete-tree `signResult`. -/
theorem signResult_full (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (sk : IntervalSecretKey PP H h v ⊤)
    (ep : Fin (2 ^ h)) (msg : M) (randomizers : List R) :
    signResult hash enc ⊤ sk ep msg randomizers =
      GXMSS.PRFDerived.signResult hash enc sk.complete ep msg randomizers := by
  unfold signResult GXMSS.PRFDerived.signResult
  congr 1
  funext wr
  exact GXMSS.Interval.signatureOfWord_full hash sk ep wr

/-- At the full interval, `run` is the complete-tree `run` for the evaluator restricted to the
complete-tree queries. -/
theorem run_full (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (evaluate : Evaluator Key M Response h v) (p : Interpretation H R Response)
    (K : ℕ) (key : Key) (pp : PP) (ep : Fin (2 ^ h)) (msg : M) :
    run hash enc evaluate p K ⊤ key pp ep msg =
      GXMSS.PRFDerived.run hash enc (fun k q => evaluate k (Query.complete q)) p.toComplete K
        key pp ep msg := by
  unfold run
  rw [ite_eq_left (Epoch.isActive_full ep), signResult_full]
  simp [GXMSS.PRFDerived.run, transientCore, intervalKeys, GXMSS.keys,
    GXMSS.PRFDerived.transientCore, starts_full, retryRandomizers,
    GXMSS.PRFDerived.retryRandomizers]

/-- At the full interval the scheme is `GXMSS.PRFDerived.scheme` for the PRF restricted to the
complete-tree queries. -/
theorem scheme_full [DecidableEq H]
    (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (prf : PRFScheme Key (Query M h v) Response) (p : Interpretation H R Response)
    (K : ℕ) :
    scheme hash enc prf p K ⊤ =
      GXMSS.PRFDerived.scheme hash enc ⟨prf.keygen, fun k q => prf.eval k (Query.complete q)⟩
        p.toComplete K := by
  unfold scheme GXMSS.PRFDerived.scheme
  congr 1
  · apply bind_congr
    intro key
    apply bind_congr
    intro pp
    exact congrArg pure (keys_full hash prf.eval p key pp)
  · funext sk ep msg
    unfold sign GXMSS.PRFDerived.sign
    rw [run_full]

end GXMSS.Interval.PRFDerived
