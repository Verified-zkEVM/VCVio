/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import HashSig.GXMSS.Interval.Scheme
public import VCVio.CryptoFoundations.IncomparableEncoding.Retry
public import VCVio.CryptoFoundations.SyncSignatureAlg.Correctness

/-!
# Correctness of generalized XMSS at active epochs

For a consistent key of `Interval.intervalScheme`, signing at an active epoch succeeds with
probability exactly `1 − failureMass ^ K`, as for `GXMSS.scheme`, and at an inactive epoch with
probability zero. So the scheme is complete on the active epochs with error `δ ^ K` when one draw
of the encoding fails with probability at most `δ` (`completePerKey_isActive`,
`complete_isActive`), and complete at the full interval (`complete_full`).
-/

public section

namespace GXMSS.Interval

open IncomparableEncoding ENNReal GXMSS.IntervalMerkle

variable {PP T X H M R : Type} {h w v : ℕ}

/-- Every key pair that interval key generation can return is consistent. -/
theorem intervalConsistent_of_mem_support_intervalKeygen [SampleableType H]
    (hash : HashInstance PP T X H h w v) (I : NonemptyInterval (Fin (2 ^ h)))
    (ks : PublicKey PP H × IntervalSecretKey PP H h v I)
    (hks : ks ∈ support (intervalKeygen hash I)) : IntervalConsistent hash I ks.1 ks.2 := by
  simp only [intervalKeygen, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hks
  obtain ⟨pp, _, starts, _, fillers, _, rfl⟩ := hks
  exact intervalConsistent_intervalKeys hash I pp starts fillers

/-- At an active epoch, signing under a consistent key succeeds exactly when the retry loop
does. -/
theorem successMass_eq_retry_isActive [SampleableType H] [SampleableType R] [DecidableEq H]
    (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K : ℕ)
    (I : NonemptyInterval (Fin (2 ^ h))) (ks : PublicKey PP H × IntervalSecretKey PP H h v I)
    (hc : IntervalConsistent hash I ks.1 ks.2) (ep : Fin (2 ^ h)) (he : ep ∈ I)
    (msg : M) :
    (intervalScheme hash enc K I).successMass ProbCompRuntime.probComp ks ep msg =
      IncomparableEncoding.Retry.successMass enc ProbCompRuntime.probComp ($ᵗ R)
        ks.2.complete.seed msg ep K := by
  rw [(intervalScheme hash enc K I).successMass_probComp_eq_of_sign_eq_map ks ep msg
    (enc.retry ($ᵗ R) ks.2.complete.seed msg ep K) (signatureOfWord hash I ks.2 ep)
    (by simp only [intervalScheme, intervalSign, ite_eq_left he])
    fun wr hwr => verify_signatureOfWord_isActive hash enc I ks.1 ks.2 hc ep he msg wr
      (IncomparableEncoding.Retry.encode_eq_some_of_mem_retry enc ($ᵗ R) ks.2.complete.seed
        msg ep K wr.1 wr.2 hwr)]
  rfl

/-- At an active epoch, signing under a consistent key succeeds with probability
`1 − failureMass ^ K`. -/
theorem successMass_eq_one_sub_pow_isActive
    [SampleableType H] [SampleableType R] [DecidableEq H]
    (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K : ℕ)
    (I : NonemptyInterval (Fin (2 ^ h))) (ks : PublicKey PP H × IntervalSecretKey PP H h v I)
    (hc : IntervalConsistent hash I ks.1 ks.2) (ep : Fin (2 ^ h)) (he : ep ∈ I)
    (msg : M) :
    (intervalScheme hash enc K I).successMass ProbCompRuntime.probComp ks ep msg =
      1 - (enc.failureMass ProbCompRuntime.probComp ($ᵗ R) ks.2.complete.seed msg ep) ^ K := by
  rw [successMass_eq_retry_isActive hash enc K I ks hc ep he]
  exact IncomparableEncoding.Retry.successMass_eq_one_sub_pow enc ProbCompRuntime.probComp
    ProbCompRuntime.samplingLaws_probComp ($ᵗ R) (losslessSampler_probComp _)
      ks.2.complete.seed msg ep K

/-- At an inactive epoch signing succeeds with probability zero. -/
theorem successMass_not_isActive [SampleableType H] [SampleableType R] [DecidableEq H]
    (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K : ℕ)
    (I : NonemptyInterval (Fin (2 ^ h))) (ks : PublicKey PP H × IntervalSecretKey PP H h v I)
    (ep : Fin (2 ^ h)) (he : ep ∉ I) (msg : M) :
    (intervalScheme hash enc K I).successMass ProbCompRuntime.probComp ks ep msg = 0 := by
  simp [SyncSignatureAlg.successMass, intervalScheme,
    intervalSign_not_isActive hash enc K I ks.2 ep msg he, SyncSignatureAlg.accepts]

/-- If one draw of the encoding fails with probability at most `δ`, then for every generated key,
active epoch and message, signing with `K` retries fails to produce a verifying signature with
probability at most `δ ^ K`. -/
theorem completePerKey_isActive [SampleableType H] [SampleableType R] [DecidableEq H]
    (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K : ℕ)
    (I : NonemptyInterval (Fin (2 ^ h))) (δ : ℝ≥0∞) (he : enc.CanonicalErrorAtMost δ) :
    (intervalScheme hash enc K I).CompleteOnPerKey ProbCompRuntime.probComp
      (· ∈ I) (δ ^ K) := by
  intro ks hks ep hactive msg
  rw [successMass_eq_one_sub_pow_isActive hash enc K I ks
    (intervalConsistent_of_mem_support_intervalKeygen hash I ks
      (((intervalScheme hash enc K I).generated_probComp_iff_mem_support ks).mp hks)) ep hactive]
  exact tsub_le_tsub_left (pow_le_pow_left' (he ks.2.complete.seed msg ep) K) 1

/-- The joint form of `completePerKey_isActive`. -/
theorem complete_isActive [SampleableType H] [SampleableType R] [DecidableEq H]
    (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K : ℕ)
    (I : NonemptyInterval (Fin (2 ^ h))) (δ : ℝ≥0∞) (he : enc.CanonicalErrorAtMost δ) :
    (intervalScheme hash enc K I).CompleteOn ProbCompRuntime.probComp (· ∈ I) (δ ^ K) :=
  (completePerKey_isActive hash enc K I δ he).completeOn

/-- At the full interval, `completePerKey_isActive` holds at every epoch. -/
theorem completePerKey_full [SampleableType H] [SampleableType R] [DecidableEq H]
    (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K : ℕ) (δ : ℝ≥0∞)
    (he : enc.CanonicalErrorAtMost δ) :
    (intervalScheme hash enc K ⊤).CompletePerKey ProbCompRuntime.probComp
      (δ ^ K) := by
  intro ks hks ep msg
  exact completePerKey_isActive hash enc K ⊤ δ he ks hks ep
    (Epoch.isActive_full ep) msg

/-- The joint form of `completePerKey_full`. -/
theorem complete_full [SampleableType H] [SampleableType R] [DecidableEq H]
    (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K : ℕ) (δ : ℝ≥0∞)
    (he : enc.CanonicalErrorAtMost δ) :
    (intervalScheme hash enc K ⊤).Complete ProbCompRuntime.probComp (δ ^ K) :=
  (completePerKey_full hash enc K δ he).complete

end GXMSS.Interval
