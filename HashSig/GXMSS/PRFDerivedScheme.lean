/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import HashSig.GXMSS.PRFDerived.Retry
public import HashSig.GXMSS.Completeness

/-!
# PRF-derived generalized XMSS

The scheme `GXMSS.scheme` with all secret material derived from one key of a keyed function
(`HashSig/GXMSS/PRFDerived/Query.lean` describes the inputs and how this relates to DKKW25 and
leanSig). The secret key is the function's key. Key generation samples it and computes the public
key of `GXMSS.keys` at the derived public parameter and chain starts (`keys_fst_transientCore`).
Signing is deterministic: it derives `budget` randomizers and returns the signature of the first
one that encodes. Verification is `GXMSS.verify`, and every signature that signing returns
verifies (`verify_of_run_output`).
-/

public section
namespace GXMSS.PRFDerived
open IncomparableEncoding GXMSS VCVio.Algorithms
variable {Key PP T X H M R Response : Type} {h w v : ℕ}

/-- The record of one signing call: its epoch, its message and the first-success result. -/
structure SigningTransition (M R H : Type) (h v : ℕ) where
  /-- The epoch of the call. -/
  epoch : Fin (2 ^ h)
  /-- The signed message. -/
  message : M
  /-- The first-success result of the call. -/
  result : SignResult R H h v

namespace SigningTransition

/-- The signature of the call, or `none` when every attempt failed. -/
@[expose] def output (transition : SigningTransition M R H h v) :
    Option (Signature R H h v) :=
  let signingResult := transition.result
  signingResult.output

end SigningTransition

/-- The key pair of an evaluator key: the public key of `GXMSS.keys` at the derived public
parameter and chain starts, and the evaluator key itself as secret key. -/
@[expose] def keys (hash : HashInstance PP T X H h w v)
    (evaluate : Evaluator Key PP M Response h v)
    (interpretation : Interpretation PP H R Response) (key : Key) :
    PublicKey PP H × Key :=
  let pp := publicSeed evaluate interpretation key
  let starts := starts evaluate interpretation key pp
  let pair := GXMSS.keys hash pp starts
  (pair.1, key)

/-- The secret key of `keys` is the evaluator key. -/
@[simp] theorem keys_snd (hash : HashInstance PP T X H h w v)
    (evaluate : Evaluator Key PP M Response h v)
    (interpretation : Interpretation PP H R Response) (key : Key) :
    (keys hash evaluate interpretation key).2 = key := rfl

/-- The `GXMSS.SecretKey` that an evaluator key stands for: the derived public parameter and
chain starts with their endpoints. -/
@[expose] def transientCore (hash : HashInstance PP T X H h w v)
    (evaluate : Evaluator Key PP M Response h v)
    (interpretation : Interpretation PP H R Response) (key : Key) :
    GXMSS.SecretKey PP H h v :=
  let pp := publicSeed evaluate interpretation key
  let starts := starts evaluate interpretation key pp
  let pair := GXMSS.keys hash pp starts
  pair.2

/-- Key generation: sample an evaluator key with `sampleKey` and return `keys` of it. -/
@[expose] def keygen (sampleKey : ProbComp Key) (hash : HashInstance PP T X H h w v)
    (evaluate : Evaluator Key PP M Response h v)
    (interpretation : Interpretation PP H R Response) :
    ProbComp (PublicKey PP H × Key) := do
  let key ← sampleKey
  pure (keys hash evaluate interpretation key)

/-- One signing call: derive `budget` randomizers for the epoch and message and run `signResult`
on them under `transientCore`. -/
@[expose] def run (budget : ℕ) (evaluate : Evaluator Key PP M Response h v)
    (interpretation : Interpretation PP H R Response)
    (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (sk : Key) (epoch : Fin (2 ^ h)) (message : M) :
    SigningTransition M R H h v :=
  let pp := publicSeed evaluate interpretation sk
  let core := transientCore hash evaluate interpretation sk
  let randomizers := retryRandomizers budget evaluate interpretation sk pp epoch message
  ⟨epoch, message, signResult hash enc core epoch message randomizers⟩

/-- Signing returns the signature of `run`, or `none` when every attempt failed. It makes no
random choice. -/
@[expose] def sign (budget : ℕ) (evaluate : Evaluator Key PP M Response h v)
    (interpretation : Interpretation PP H R Response)
    (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (sk : Key) (epoch : Fin (2 ^ h)) (message : M) :
    ProbComp (Option (Signature R H h v)) :=
  pure (run budget evaluate interpretation hash enc sk epoch message).output

/-- With a budget of zero, `run` is exhaustion with nothing consumed. -/
theorem run_zero (evaluate : Evaluator Key PP M Response h v)
    (interpretation : Interpretation PP H R Response)
    (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (sk : Key) (epoch : Fin (2 ^ h)) (message : M) :
    run 0 evaluate interpretation hash enc sk epoch message =
      ⟨epoch, message, .exhausted []⟩ := rfl

/-- A signature returned by `signResult` is `GXMSS.signatureOfWord` of a word and a randomizer
that encode the message. -/
theorem exists_encode_of_signResult_output (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (sk : GXMSS.SecretKey PP H h v) (epoch : Fin (2 ^ h)) (message : M)
    (randomizers : List R) (signature : Signature R H h v)
    (hsig : (signResult hash enc sk epoch message randomizers).output = some signature) :
    ∃ wr : Codeword v (2 ^ w) × R, enc.encode sk.seed message wr.2 epoch = some wr.1 ∧
      signature = GXMSS.signatureOfWord hash sk epoch wr := by
  induction randomizers with
  | nil => simp [signResult_nil, FirstSuccess.Result.output] at hsig
  | cons randomizer remaining ih =>
    rw [signResult_cons] at hsig
    cases hword : enc.encode sk.seed message randomizer epoch with
    | some word =>
      rw [hword] at hsig
      exact ⟨(word, randomizer), hword, by simpa [FirstSuccess.Result.output, eq_comm] using hsig⟩
    | none =>
      rw [hword] at hsig
      cases hrest : signResult hash enc sk epoch message remaining with
      | success found attempt consumed =>
        rw [hrest] at hsig
        exact ih (by simpa [hrest, FirstSuccess.Result.output] using hsig)
      | exhausted consumed =>
        rw [hrest] at hsig
        simp [FirstSuccess.Result.output] at hsig

/-- The public key of `keys` and the secret key `transientCore` are the key pair `GXMSS.keys` at
the derived public parameter and chain starts. -/
theorem keys_fst_transientCore (hash : HashInstance PP T X H h w v)
    (evaluate : Evaluator Key PP M Response h v)
    (interpretation : Interpretation PP H R Response) (key : Key) :
    ((keys hash evaluate interpretation key).1, transientCore hash evaluate interpretation key) =
      GXMSS.keys hash (publicSeed evaluate interpretation key)
        (starts evaluate interpretation key (publicSeed evaluate interpretation key)) := rfl

/-- A signature that `run` returns verifies under the public key of `keys`. -/
theorem verify_of_run_output [DecidableEq H] (budget : ℕ)
    (evaluate : Evaluator Key PP M Response h v)
    (interpretation : Interpretation PP H R Response)
    (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (key : Key) (epoch : Fin (2 ^ h)) (message : M) (signature : Signature R H h v)
    (hsig : (run budget evaluate interpretation hash enc key epoch message).output =
      some signature) :
    GXMSS.verify hash enc (keys hash evaluate interpretation key).1 epoch message signature =
      true := by
  obtain ⟨wr, hword, rfl⟩ := exists_encode_of_signResult_output hash enc
    (transientCore hash evaluate interpretation key) epoch message _ signature hsig
  have hc := GXMSS.consistent_keys hash (publicSeed evaluate interpretation key)
    (starts evaluate interpretation key (publicSeed evaluate interpretation key))
  rw [← keys_fst_transientCore] at hc
  exact GXMSS.verify_signatureOfWord hash enc _ _ hc epoch message wr hword

/-- PRF-derived generalized XMSS as a synchronized signature scheme. -/
@[expose] def scheme [DecidableEq H]
    (sampleKey : ProbComp Key)
    (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (evaluate : Evaluator Key PP M Response h v)
    (interpretation : Interpretation PP H R Response) (budget : ℕ) :
    SyncSignatureAlg ProbComp M (PublicKey PP H) (Key)
      (Signature R H h v) (Fin (2 ^ h)) where
  keygen := keygen sampleKey hash evaluate interpretation
  sign := sign budget evaluate interpretation hash enc
  verify := GXMSS.verify hash enc

end GXMSS.PRFDerived
