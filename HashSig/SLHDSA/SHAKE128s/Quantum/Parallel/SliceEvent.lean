/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.SliceUniform
public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.SliceAgreement
import all VCVio.Quantum.Oracle.Compressed.TotalTable

/-!
# One terminal effect for the parallel forgery cases

A single decompression measures the union of the exceptional public
prefix, hidden verifier matches, structural targets and fresh coverage.
The classifier uses the actual signature log to recover the signing nonces.
-/

public section
open Quantum Matrix OracleComp OracleSpec
open scoped ENNReal ComplexOrder Kronecker
namespace SLHDSA.SHAKE128s.CanonicalOverlay.Wire
open QuantumRuntime QuantumComp ForsCoverage CanonicalAvailability HiddenVerifier QuantumGame

variable {D : Finset Bytes} (setup : Setup) (event : RowEvent D)
local notation "DB" => Database D DigestBits

/-- Only complete tables contribute to the diagonal event. -/
@[expose] def rowPredicate (y : Game.Forgery) (h : List HashOutput) (log : Game.SigningLog)
    (f : DB) : Prop :=
  (∀ x, (f x).isSome) ∧ event f.lookup y h log = true

open Classical in
/-- Read the event on the decompressed database, leaving the workspace alone. -/
@[expose] noncomputable def rowTest : Terminal D :=
  fun U y _ h log ρ => ENNReal.ofReal
    (MatrixMap.conj ((1 : Matrix U U ℂ) ⊗ₖ readoutKraus (rowPredicate event y h log)) ρ).trace.re

/-- The terminal event uses the public transcript and the raw table alone. -/
theorem rowTest_stable : Terminal.IgnoresCache (rowTest event) :=
  fun _ _ _ _ _ _ => rfl

/-- Every row event gives a contraction on arbitrary joint states. -/
theorem rowTest_comparison (U : QReg) (y : Game.Forgery) (c : NonceCache)
    (h : List HashOutput) (log : Game.SigningLog) :
    RootComparison (rowTest event U y c h log) := by
  classical
  exact RootComparison.trace (MatrixMap.isCP_conj _)
    (MatrixMap.isTNI_conj (posSemidef_one_sub_one_kronecker_readoutKraus _))

/-- The row measurement agrees with the Boolean test on every diagonal block. -/
theorem rowTest_readsRows : ReadsRows (rowTest event) event := by
  classical
  intro U y c h log π hp
  unfold rowTest
  rw [compressTotalTable, trace_conj_one_kronecker_readoutKraus_compress_purified,
    Complex.re_sum, tsum_fintype]
  have nonneg (F : D → DigestBits) :
      0 ≤ ((MatrixMap.conj (evalRow F)).amplifyLeft U π).trace.re := by
    rw [MatrixMap.amplifyLeft_conj]
    exact ((MatrixMap.isCP_conj _).posSemidef hp).trace_re_nonneg
  rw [ENNReal.ofReal_sum_of_nonneg (by
    intro F _
    split
    · exact nonneg F
    · simp)]
  refine Finset.sum_congr rfl fun F _ => ?_
  have eq : rowPredicate event y h log (Database.ofFun F) ↔ event F y h log = true := by
    unfold rowPredicate
    rw [Database.lookup_ofFun]
    exact and_iff_right (fun _ => rfl)
  simp only [eq]
  split <;> simp

open Classical in
/-- The full set of terminal causes, including a possible encoding collision
between a public prefix and a structural address. -/
@[expose] noncomputable def jointEvent (D : Finset Bytes) : RowEvent D :=
  fun F y h log => decide (HashSeparation.Possible (setup.publicSeed, setup.pk.root) ∨
    VerifierHit (rawBase D F) setup h y ∨ GoodTargetReadAtAvailable setup (rawBase D F) h y ∨
    FreshCoveredDigest setup (rawBase D F) (loggedNonce log) h y log)

/-- Fresh acceptance by the patched verifier implies the common event on
any tracked log outside the public seed and submitted nonce stops. -/
theorem jointEvent_of_accept (key : Digest) (tape : Bytes → HashOutput) (F : D → DigestBits)
    {memo : Bytes → Digest} {h : List HashOutput} {log : Game.SigningLog} (y : Game.Forgery)
    (tracks : SigningLogTracks setup (rawBase D F) memo log h)
    (different : some setup.publicSeed ≠ some key)
    (live : submittedNonce y ≠ some key)
    (fresh : Game.Fresh log y)
    (win : wireVerifyResult (QueryCache.ofFn fun x => some (full setup
      (framedPatch tape key setup.publicSeed (rawBase D F)) x))
        setup.pk y.message y.signature = true) :
    jointEvent setup D F y h log = true := by
  classical
  unfold jointEvent
  apply decide_eq_true
  by_cases sep : HashSeparation.Possible (setup.publicSeed, setup.pk.root)
  · exact Or.inl sep
  refine Or.inr ?_
  by_cases hit : VerifierHit (rawBase D F) setup h y
  · exact Or.inl hit
  have eq := wireVerifyResult_eq_of_slice_live { setup with prf := key }
    tape (rawBase D F) y different live
  have accepted := eq.symm.trans win
  have opened := (wire_verify_eq_of_not_verifierHit (rawBase D F) setup h y hit).symm.trans accepted
  rcases cases_of_openVerifierAccept_firstDeviation setup (rawBase D F) h y sep opened with
    bad | target | ⟨frame, sig, framed, parsed, canonical, covered⟩
  · exact False.elim (hit bad)
  · exact Or.inr (Or.inl target)
  · exact Or.inr (Or.inr ((freshCoveredDigest_loggedNonce_iff tracks y).mpr
      ⟨frame, sig, framed, parsed,
        not_loggedDigestAddress_of_canonical tracks fresh framed parsed canonical, covered⟩))

end SLHDSA.SHAKE128s.CanonicalOverlay.Wire
