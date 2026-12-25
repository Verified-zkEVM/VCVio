/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import HashSig.GXMSS.PRFDerived.Retry
public import HashSig.GXMSS.Completeness
public import VCVio.CryptoFoundations.PRF

/-!
# PRF-derived generalized XMSS

The scheme `GXMSS.scheme` with its chain starts and signing randomizers derived from one key of a
keyed function (`HashSig/GXMSS/PRFDerived/Query.lean` describes the inputs and how this relates to
DKKW25 and leanSig), given as a `PRFScheme`. The secret key is the function's key together with
the public parameter. Key generation samples the key and, independently, the public parameter from
the hash's seed generator. The public key is that of `GXMSS.keys` at that parameter and the
derived chain starts (`keys_fst_transientCore`).
Signing is deterministic: it derives `budget` randomizers and returns the signature of the first
one that encodes. Verification is `GXMSS.verify`, and every signature that signing returns
verifies (`verify_of_run_output`).
-/

public section
namespace GXMSS.PRFDerived
open IncomparableEncoding GXMSS VCVio.Algorithms
variable {Key PP T X H M R Response : Type} {h w v : ℕ}

/-- The key pair of an evaluator key and a public parameter. The public key is that of
`GXMSS.keys` at the parameter and the derived chain starts. The secret key is the evaluator key
with the parameter. -/
@[expose] def keys (hash : HashInstance PP T X H h w v)
    (evaluate : Evaluator Key M Response h v)
    (interpretation : Interpretation H R Response) (key : Key) (pp : PP) :
    PublicKey PP H × (Key × PP) :=
  ((GXMSS.keys hash pp (starts evaluate interpretation key)).1, (key, pp))

/-- The secret key of `keys` is the evaluator key with the public parameter. -/
@[simp] theorem keys_snd (hash : HashInstance PP T X H h w v)
    (evaluate : Evaluator Key M Response h v)
    (interpretation : Interpretation H R Response) (key : Key) (pp : PP) :
    (keys hash evaluate interpretation key pp).2 = (key, pp) := rfl

/-- The `GXMSS.SecretKey` that an evaluator key and a public parameter stand for: the parameter
and the derived chain starts with their endpoints. -/
@[expose] def transientCore (hash : HashInstance PP T X H h w v)
    (evaluate : Evaluator Key M Response h v)
    (interpretation : Interpretation H R Response) (key : Key) (pp : PP) :
    GXMSS.SecretKey PP H h v :=
  (GXMSS.keys hash pp (starts evaluate interpretation key)).2

/-- The public key of `keys` and the secret key `transientCore` are the key pair `GXMSS.keys` at
the public parameter and the derived chain starts. -/
theorem keys_fst_transientCore (hash : HashInstance PP T X H h w v)
    (evaluate : Evaluator Key M Response h v)
    (interpretation : Interpretation H R Response) (key : Key) (pp : PP) :
    ((keys hash evaluate interpretation key pp).1,
        transientCore hash evaluate interpretation key pp) =
      GXMSS.keys hash pp (starts evaluate interpretation key) := rfl

/-- One signing call: derive `budget` randomizers for the epoch and message and run `signResult`
on them under `transientCore`. The result records the attempt number and the consumed
randomizers as well as the signature. -/
@[expose] def run (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (evaluate : Evaluator Key M Response h v)
    (interpretation : Interpretation H R Response) (budget : ℕ)
    (key : Key) (pp : PP) (epoch : Fin (2 ^ h)) (message : M) :
    FirstSuccess.Result R (Signature R H h v) :=
  signResult hash enc (transientCore hash evaluate interpretation key pp) epoch message
    (retryRandomizers budget evaluate interpretation key epoch message)

/-- Signing under the secret key `sk` returns the signature of `run`, or `none` when every attempt
failed. It makes no random choice. -/
@[expose] def sign (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (evaluate : Evaluator Key M Response h v)
    (interpretation : Interpretation H R Response) (budget : ℕ)
    (sk : Key × PP) (epoch : Fin (2 ^ h)) (message : M) :
    ProbComp (Option (Signature R H h v)) :=
  pure (run hash enc evaluate interpretation budget sk.1 sk.2 epoch message).output

/-- With a budget of zero, `run` is exhaustion with nothing consumed. -/
@[simp] theorem run_zero (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (evaluate : Evaluator Key M Response h v)
    (interpretation : Interpretation H R Response)
    (key : Key) (pp : PP) (epoch : Fin (2 ^ h)) (message : M) :
    run hash enc evaluate interpretation 0 key pp epoch message = .exhausted [] := rfl

/-- A signature that `run` returns verifies under the public key of `keys`. -/
theorem verify_of_run_output [DecidableEq H] (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (evaluate : Evaluator Key M Response h v)
    (interpretation : Interpretation H R Response) (budget : ℕ)
    (key : Key) (pp : PP) (epoch : Fin (2 ^ h)) (message : M) (signature : Signature R H h v)
    (hsig : (run hash enc evaluate interpretation budget key pp epoch message).output =
      some signature) :
    GXMSS.verify hash enc (keys hash evaluate interpretation key pp).1 epoch message signature =
      true := by
  obtain ⟨wr, hword, rfl⟩ := exists_encode_of_signResult_output hash enc
    (transientCore hash evaluate interpretation key pp) epoch message _ signature hsig
  have hc := GXMSS.consistent_keys hash pp (starts evaluate interpretation key)
  rw [← keys_fst_transientCore] at hc
  exact GXMSS.verify_signatureOfWord hash enc _ _ hc epoch message wr hword

/-- PRF-derived generalized XMSS as a synchronized signature scheme: key generation samples a key
of `prf` and, independently, a public parameter from the hash's seed generator; the chain starts
and randomizers are derived from `prf.eval` at that key. -/
@[expose] def scheme [DecidableEq H]
    (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (prf : PRFScheme Key (Query M h v) Response)
    (interpretation : Interpretation H R Response) (budget : ℕ) :
    SyncSignatureAlg ProbComp M (PublicKey PP H) (Key × PP) (Signature R H h v) (Fin (2 ^ h)) where
  keygen := do
    let key ← prf.keygen
    let pp ← (HashInstance.thf hash).seedGen
    pure (keys hash prf.eval interpretation key pp)
  sign := sign hash enc prf.eval interpretation budget
  verify := GXMSS.verify hash enc

end GXMSS.PRFDerived
