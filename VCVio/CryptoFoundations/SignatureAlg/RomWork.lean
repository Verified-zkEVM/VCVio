/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.CryptoFoundations.SignatureAlg.RomQueryCount
import VCVio.OracleComp.QueryTracking.QueryBound.Writer

/-!
# Hash queries of the whole unforgeability experiment

`SignatureAlg.UnforgeableAdversary.RomQueryBound` counts only the queries of the adversary's own
program. This file bounds the hash queries of the whole SUF-CMA experiment
`SignatureAlg.strongUnforgeableExperiment` for a scheme over `unifSpec + hs`: key generation, the
adversary's own queries, the queries of each signing call it triggers, and the final
verification. The bounds on the scheme's algorithms are hypotheses, collected in
`SignatureAlg.RomWorkBounds`. They must count every hash query the algorithm makes, including the
queries that derive secret values or message randomizers.

Every bound in this file counts hash queries (`SignatureAlg.IsAmbientHashQuery`, not uniform
samples) on every path of the program, repeated queries included. A query counts whether or not
a random oracle would answer it from its cache.

## Main definitions

* `SignatureAlg.IsAmbientHashQuery`: a query of a program over `unifSpec + hs` to the hash
  oracle `hs`.
* `SignatureAlg.RomWorkBounds alg keygen sign verify`: key generation, one signing call and one
  verification of `alg` make at most `keygen`, `sign` and `verify` hash queries.

## Main statements

* `SignatureAlg.isQueryBoundP_runWithSigningOracle`: an adversary that makes at most `qh` hash
  queries and `qs` signing queries, run with a signing oracle whose every call makes at most
  `sign` hash queries, makes at most `qh + qs * sign` hash queries in total.
* `SignatureAlg.isQueryBoundP_strongUnforgeableExperiment`: the SUF-CMA experiment makes at most
  `keygen + (qh + qs * sign) + verify` hash queries.
-/
public section

open OracleComp OracleSpec

namespace SignatureAlg

variable {ι : Type} {hs : OracleSpec ι} {M PK SK S : Type}

/-- Hash and signing limits are the two coordinates of one prefix budget. -/
theorem UnforgeableAdversary.romQueryBound_iff_isChargeBound
    {alg : SignatureAlg (OracleComp (unifSpec + hs)) M PK SK S}
    (adv : UnforgeableAdversary alg) (qh qs : ℕ) :
    adv.RomQueryBound qh qs ↔ ∀ pk, (adv.main pk).IsChargeBound (fun t =>
      (if IsHashQuery (hs := hs) (M := M) (S := S) t then 1 else 0,
       if IsSignQuery (hs := hs) (M := M) (S := S) t then 1 else 0)) (qh, qs) :=
  forall_congr' fun _ => PFunctor.FreeM.isChargeBound_prod_iff.symm

/-- A query of an algorithm over `unifSpec + hs` to the hash oracle `hs`, as opposed to a
private uniform sample. -/
@[expose] def IsAmbientHashQuery : (unifSpec + hs).Domain → Prop
  | .inl _ => False
  | .inr _ => True

instance : DecidablePred (IsAmbientHashQuery (hs := hs)) := by
  rintro (_ | _) <;> simp only [IsAmbientHashQuery] <;> infer_instance

/-- Bounds on the hash queries of the algorithms of `alg`: on every path, key generation makes
at most `keygen` hash queries, one signing call at most `sign`, and one verification at most
`verify`. Repeated queries count. The bounds include the hash queries that derive secret values
or message randomizers (for example a message PRF). -/
structure RomWorkBounds (alg : SignatureAlg (OracleComp (unifSpec + hs)) M PK SK S)
    (keygen sign verify : ℕ) : Prop where
  /-- Key generation makes at most `keygen` hash queries. -/
  keygen_bound : IsQueryBoundP alg.keygen (IsAmbientHashQuery (hs := hs)) keygen
  /-- For every public key, secret key and message, signing makes at most `sign` hash queries,
  including those that derive secret values or randomizers. -/
  sign_bound : ∀ pk sk msg,
    IsQueryBoundP (alg.sign pk sk msg) (IsAmbientHashQuery (hs := hs)) sign
  /-- For every public key, message and signature, verification makes at most `verify` hash
  queries. -/
  verify_bound : ∀ pk msg sig,
    IsQueryBoundP (alg.verify pk msg sig) (IsAmbientHashQuery (hs := hs)) verify

/-- If `oa` makes at most `qh` hash queries and at most `qs` signing queries on every path, and
each signing call `alg.sign key sk msg` makes at most `sign` hash queries, then running `oa` with
the signing oracle makes at most `qh + qs * sign` hash queries on every path: its own hash
queries and those of each signing call. -/
theorem isQueryBoundP_runWithSigningOracle
    (alg : SignatureAlg (OracleComp (unifSpec + hs)) M PK SK S)
    (key : PK) (sk : SK) {α : Type} (oa : OracleComp ((unifSpec + hs) + (M →ₒ S)) α)
    {qh qs sign : ℕ} (hh : IsQueryBoundP oa (IsHashQuery (hs := hs) (M := M) (S := S)) qh)
    (hsign : IsQueryBoundP oa (IsSignQuery (hs := hs) (M := M) (S := S)) qs)
    (hsignAlg : ∀ msg,
      IsQueryBoundP (alg.sign key sk msg) (IsAmbientHashQuery (hs := hs)) sign) :
    IsQueryBoundP (alg.runWithSigningOracle key sk oa) (IsAmbientHashQuery (hs := hs))
      (qh + qs * sign) := by
  unfold IsQueryBoundP at hh hsign
  have joint := hh.add (hsign.nsmul sign)
  simp only [smul_eq_mul, mul_ite, mul_one, mul_zero, add_zero, mul_comm sign qs] at joint
  rw [runWithSigningOracle, isQueryBoundP_iff_isChargeBound]
  refine isChargeBound_writerT_run_simulateQ ?_ joint
  intro t
  rw [← isQueryBoundP_iff_isChargeBound]
  rcases t with (n | t) | msg
  · simp [IsHashQuery, IsSignQuery, IsAmbientHashQuery, QueryImpl.passthrough_add]
  · simp [IsHashQuery, IsSignQuery, IsAmbientHashQuery, QueryImpl.passthrough_add]
  · simpa [IsHashQuery, IsSignQuery, QueryImpl.passthrough_add, signingOracle] using
      hsignAlg msg

/-- The SUF-CMA experiment makes at most `keygen + (qh + qs * sign) + verify` hash queries on
every path: `keygen` for key generation, `qh` for the adversary's own hash queries, `sign` for
each of its at most `qs` signing queries, and `verify` for the final verification. The adversary
bounds come from `RomQueryBound` and the algorithm bounds from `RomWorkBounds`. Repeated queries
count, including those a random oracle answers from its cache. -/
theorem isQueryBoundP_strongUnforgeableExperiment
    (alg : SignatureAlg (OracleComp (unifSpec + hs)) M PK SK S)
    (adv : StrongUnforgeableAdversary alg) {qh qs keygen sign verify : ℕ}
    (hadv : adv.RomQueryBound qh qs) (honest : RomWorkBounds alg keygen sign verify) :
    IsQueryBoundP (strongUnforgeableExperiment adv) (IsAmbientHashQuery (hs := hs))
      (keygen + (qh + qs * sign) + verify) := by
  unfold strongUnforgeableExperiment
  refine (isQueryBoundP_bind (m := qh + qs * sign + verify)
    honest.keygen_bound ?_).mono (by omega)
  intro keys _
  apply isQueryBoundP_bind
    (isQueryBoundP_runWithSigningOracle alg keys.1 keys.2 (adv.main keys.1)
      (hadv keys.1).1 (hadv keys.1).2 (honest.sign_bound keys.1 keys.2))
  intro result _
  simpa using honest.verify_bound keys.1 result.1.1 result.1.2

end SignatureAlg
