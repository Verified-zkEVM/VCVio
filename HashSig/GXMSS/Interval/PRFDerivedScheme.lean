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

The scheme `GXMSS.Interval.intervalScheme` with all secret material derived from one key of a keyed
function. Its inputs are those of `GXMSS.PRFDerived.Query` and one more kind for the filler of
each frontier node. Chain starts are derived only at active epochs; inactive epochs reuse the
starts of the first active epoch. Only the active rows affect the public key and the signatures
at active epochs (`GXMSS.Interval.publicKey_eq_of_active_starts_eq`,
`GXMSS.Interval.signatureOfWord_eq_of_active_starts_eq`). Every signature that signing returns
verifies (`verify_of_run_output`), and at the full interval the scheme is
`GXMSS.PRFDerived.scheme` (`scheme_full`).
-/

public section

namespace GXMSS.Interval.PRFDerived

open IncomparableEncoding GXMSS GXMSS.IntervalMerkle VCVio.Algorithms

variable {Key PP T X H M R Response : Type} {h w v : ℕ}

/-- Complete-tree inputs together with the disjoint inactive-frontier family. -/
inductive Query (PP M : Type) (h v : ℕ) where
  /-- One of the three complete-tree query families. -/
  | complete (query : GXMSS.PRFDerived.Query PP M h v)
  /-- A maximal inactive subtree root at its raw tree coordinates. -/
  | filler (pp : PP) (level : Fin (h + 1)) (index : Fin (2 ^ h))
  deriving DecidableEq

/-- The distinguished complete-tree public-parameter coordinate. -/
@[match_pattern] abbrev Query.publicSeed : Query PP M h v := .complete .publicSeed

/-- A complete-tree chain-start coordinate in the extended domain. -/
@[match_pattern] abbrev Query.start (pp : PP) (epoch : Fin (2 ^ h)) (chain : Fin v) :
    Query PP M h v := .complete (.start pp epoch chain)

/-- A complete-tree retry coordinate in the extended domain. -/
@[match_pattern] abbrev Query.retry (pp : PP) (epoch : Fin (2 ^ h)) (message : M)
    (attempt : ℕ) : Query PP M h v := .complete (.retry pp epoch message attempt)

/-- A shared keyed evaluator on all four query families. -/
abbrev Evaluator (Key PP M Response : Type) (h v : ℕ) :=
  Key → Query PP M h v → Response

/-- Complete-tree response projections with an additional inactive-frontier digest. -/
structure Interpretation (PP H R Response : Type) extends
    toComplete : GXMSS.PRFDerived.Interpretation PP H R Response where
  /-- Interpret an inactive-frontier response as its committed digest. -/
  fillerDigest : Response → H

/-- The embedding of the complete-tree queries is injective. -/
theorem Query.complete_injective : Function.Injective
    (Query.complete : GXMSS.PRFDerived.Query PP M h v → Query PP M h v) :=
  fun _ _ hab => Query.complete.inj hab

/-- The public seed uses the distinguished query. -/
@[expose] def publicSeed (evaluate : Evaluator Key PP M Response h v)
    (p : Interpretation PP H R Response) (key : Key) : PP :=
  p.publicParameter (evaluate key .publicSeed)

/-- Evaluate exactly the active start coordinates and copy their deterministic extension. -/
@[expose] def starts (I : NonemptyInterval (Fin (2 ^ h)))
    (evaluate : Evaluator Key PP M Response h v)
    (p : Interpretation PP H R Response) (key : Key) (pp : PP) :
    Fin (2 ^ h) → Fin v → H :=
  extendStarts I fun i chain => p.chainStart (evaluate key (.start pp (activeEpoch I i) chain))

/-- Each maximal inactive root uses its raw level/index query under the derived parameter. -/
@[expose] def fillers (I : NonemptyInterval (Fin (2 ^ h)))
    (evaluate : Evaluator Key PP M Response h v)
    (p : Interpretation PP H R Response) (key : Key) (pp : PP) : Fillers I H :=
  fun node => p.fillerDigest (evaluate key (.filler pp node.val.1 node.val.2))

/-- Transient material is recomputed from the one retained evaluator key. -/
@[expose] def transientCore (hash : HashInstance PP T X H h w v)
    (I : NonemptyInterval (Fin (2 ^ h)))
    (evaluate : Evaluator Key PP M Response h v) (p : Interpretation PP H R Response)
    (key : Key) : IntervalSecretKey PP H h v I :=
  (intervalKeys hash I (publicSeed evaluate p key)
    (starts I evaluate p key (publicSeed evaluate p key))
    (fillers I evaluate p key (publicSeed evaluate p key))).2

/-- Assemble the mixed root and retain only the evaluator key. -/
@[expose] def keys (hash : HashInstance PP T X H h w v) (I : NonemptyInterval (Fin (2 ^ h)))
    (evaluate : Evaluator Key PP M Response h v) (p : Interpretation PP H R Response)
    (key : Key) : PublicKey PP H × Key :=
  ((intervalKeys hash I (publicSeed evaluate p key)
    (starts I evaluate p key (publicSeed evaluate p key))
    (fillers I evaluate p key (publicSeed evaluate p key))).1, key)

/-- The `K` randomizers derived for one epoch and message, in attempt order: those of the
complete-tree scheme for the evaluator restricted to the complete-tree queries. -/
@[expose] def retryRandomizers (K : ℕ) (evaluate : Evaluator Key PP M Response h v)
    (p : Interpretation PP H R Response) (key : Key) (pp : PP)
    (ep : Fin (2 ^ h)) (msg : M) : List R :=
  GXMSS.PRFDerived.retryRandomizers K (fun k q => evaluate k (Query.complete q))
    p.toComplete key pp ep msg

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
    (evaluate : Evaluator Key PP M Response h v) (p : Interpretation PP H R Response)
    (K : ℕ) (I : NonemptyInterval (Fin (2 ^ h))) (key : Key) (ep : Fin (2 ^ h)) (msg : M) :
    FirstSuccess.Result R (Signature R H h v) :=
  if ep ∈ I then
    signResult hash enc I (transientCore hash I evaluate p key) ep msg
      (retryRandomizers K evaluate p key (publicSeed evaluate p key) ep msg)
  else .exhausted []

/-- Signing returns the signature of `run`, or `none` when every attempt failed or the epoch is
inactive. It makes no random choice. -/
@[expose] def sign (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (evaluate : Evaluator Key PP M Response h v) (p : Interpretation PP H R Response)
    (K : ℕ) (I : NonemptyInterval (Fin (2 ^ h))) (key : Key) (ep : Fin (2 ^ h)) (msg : M) :
    ProbComp (Option (Signature R H h v)) :=
  pure (run hash enc evaluate p K I key ep msg).output

/-- At an inactive epoch, `run` is exhaustion with nothing consumed. -/
theorem run_of_not_isActive (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (evaluate : Evaluator Key PP M Response h v) (p : Interpretation PP H R Response)
    (K : ℕ) (I : NonemptyInterval (Fin (2 ^ h))) (key : Key) (ep : Fin (2 ^ h)) (msg : M)
    (he : ep ∉ I) :
    run hash enc evaluate p K I key ep msg = .exhausted [] := by
  simp [run, he]

/-- At an inactive epoch, signing returns `none`. -/
theorem sign_of_not_isActive (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (evaluate : Evaluator Key PP M Response h v) (p : Interpretation PP H R Response)
    (K : ℕ) (I : NonemptyInterval (Fin (2 ^ h))) (key : Key) (ep : Fin (2 ^ h)) (msg : M)
    (he : ep ∉ I) :
    sign hash enc evaluate p K I key ep msg = pure none := by
  simp [sign, run_of_not_isActive hash enc evaluate p K I key ep msg he,
    FirstSuccess.Result.output]

/-- With a budget of zero, `run` is exhaustion with nothing consumed, at every epoch. -/
theorem run_zero (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (evaluate : Evaluator Key PP M Response h v) (p : Interpretation PP H R Response)
    (I : NonemptyInterval (Fin (2 ^ h))) (key : Key) (ep : Fin (2 ^ h)) (msg : M) :
    run hash enc evaluate p 0 I key ep msg = .exhausted [] := by
  simp [run, retryRandomizers, GXMSS.PRFDerived.retryRandomizers, signResult,
    FirstSuccess.Result.map]

/-- A signature that `run` returns verifies under the public key of `keys`. -/
theorem verify_of_run_output [DecidableEq H] (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (evaluate : Evaluator Key PP M Response h v) (p : Interpretation PP H R Response)
    (K : ℕ) (I : NonemptyInterval (Fin (2 ^ h))) (key : Key) (ep : Fin (2 ^ h)) (msg : M)
    (signature : Signature R H h v)
    (hsig : (run hash enc evaluate p K I key ep msg).output = some signature) :
    GXMSS.verify hash enc (keys hash I evaluate p key).1 ep msg signature = true := by
  by_cases he : ep ∈ I
  · simp only [run, ite_eq_left he, signResult, FirstSuccess.Result.output_map,
      Option.map_eq_some_iff] at hsig
    obtain ⟨wr, hout, rfl⟩ := hsig
    have hword := GXMSS.PRFDerived.encode_of_retryResult_output enc _ msg ep _ wr hout
    have hc := intervalConsistent_intervalKeys hash I (publicSeed evaluate p key)
      (starts I evaluate p key (publicSeed evaluate p key))
      (fillers I evaluate p key (publicSeed evaluate p key))
    exact GXMSS.Interval.verify_signatureOfWord_isActive hash enc I _ _ hc ep he msg wr hword
  · simp [run_of_not_isActive hash enc evaluate p K I key ep msg he,
      FirstSuccess.Result.output] at hsig

/-- PRF-derived generalized XMSS with active interval `I` as a synchronized signature scheme: key
generation samples a key of `prf`, and everything else is derived from `prf.eval` at that key. -/
@[expose] def scheme [DecidableEq H]
    (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (prf : PRFScheme Key (Query PP M h v) Response) (p : Interpretation PP H R Response)
    (K : ℕ) (I : NonemptyInterval (Fin (2 ^ h))) :
    SyncSignatureAlg ProbComp M (PublicKey PP H) Key (Signature R H h v) (Fin (2 ^ h)) where
  keygen := do
    let key ← prf.keygen
    pure (keys hash I prf.eval p key)
  sign := sign hash enc prf.eval p K I
  verify := GXMSS.verify hash enc

/-- The full interval evaluates every start at its original three-family coordinate. -/
theorem starts_full (evaluate : Evaluator Key PP M Response h v)
    (p : Interpretation PP H R Response) (key : Key) (pp : PP) :
    starts ⊤ evaluate p key pp = GXMSS.PRFDerived.starts
      (fun k q => evaluate k (Query.complete q)) p.toComplete key pp := by
  funext ep chain
  unfold starts extendStarts
  rw [dite_eq_left (Epoch.isActive_full ep)]
  simp [activeEpoch, show (⊤ : NonemptyInterval (Fin (2 ^ h))).fst = 0 from rfl,
    GXMSS.PRFDerived.starts]

/-- At full range, the public root and the retained evaluator key are the complete scheme's. -/
theorem keys_full (hash : HashInstance PP T X H h w v)
    (evaluate : Evaluator Key PP M Response h v) (p : Interpretation PP H R Response)
    (key : Key) : keys hash ⊤ evaluate p key =
      GXMSS.PRFDerived.keys hash (fun k q => evaluate k (Query.complete q)) p.toComplete key := by
  simp [keys, GXMSS.PRFDerived.keys, intervalKeys_eq, GXMSS.keys,
    GXMSS.IntervalMerkle.root_full, starts_full, publicSeed, GXMSS.PRFDerived.publicSeed]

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
    (evaluate : Evaluator Key PP M Response h v) (p : Interpretation PP H R Response)
    (K : ℕ) (key : Key) (ep : Fin (2 ^ h)) (msg : M) :
    run hash enc evaluate p K ⊤ key ep msg =
      GXMSS.PRFDerived.run hash enc (fun k q => evaluate k (Query.complete q)) p.toComplete K
        key ep msg := by
  unfold run
  rw [ite_eq_left (Epoch.isActive_full ep), signResult_full]
  simp [GXMSS.PRFDerived.run, transientCore, intervalKeys, GXMSS.keys,
    GXMSS.PRFDerived.transientCore, starts_full, publicSeed, GXMSS.PRFDerived.publicSeed,
    retryRandomizers, GXMSS.PRFDerived.retryRandomizers]

/-- At the full interval the scheme is `GXMSS.PRFDerived.scheme` for the PRF restricted to the
complete-tree queries. -/
theorem scheme_full [DecidableEq H]
    (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (prf : PRFScheme Key (Query PP M h v) Response) (p : Interpretation PP H R Response)
    (K : ℕ) :
    scheme hash enc prf p K ⊤ =
      GXMSS.PRFDerived.scheme hash enc ⟨prf.keygen, fun k q => prf.eval k (Query.complete q)⟩
        p.toComplete K := by
  unfold scheme GXMSS.PRFDerived.scheme
  congr 1
  · apply bind_congr
    intro key
    exact congrArg pure (keys_full hash prf.eval p key)
  · funext key ep msg
    unfold sign GXMSS.PRFDerived.sign
    rw [run_full]

end GXMSS.Interval.PRFDerived
