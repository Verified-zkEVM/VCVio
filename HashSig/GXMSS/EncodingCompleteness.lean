/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/

module
public import HashSig.GXMSS.Completeness
public import VCVio.CryptoFoundations.IncomparableEncoding.TargetSum
public import VCVio.CryptoFoundations.IncomparableEncoding.Winternitz

/-!
# Correctness of generalized XMSS at the Winternitz and target-sum encodings

Lemma 3 of DKKW25 (`GXMSS.completePerKey`) at the two incomparable encodings of the paper, with the
canonical uniform randomizer sampler.

The Winternitz encoding (Construction 5) has error zero (Lemma 5, `Winternitz.errorAtMost_zero`).
Signing with `K` retries then fails with probability at most `0 ^ K`. This bound is zero for every
`K ≥ 1`. At `K = 0` it is one, because signing with zero retries never returns a signature.

The target-sum encoding (Construction 6) with an `ε`-uniform message hash has error at most
`ε + 1 - η_T / 2^(wv)` (Lemma 7, `TargetSum.errorAtMost`). Signing with `K` retries then fails with
probability at most the `K`th power of this bound. That power is below one only when `K ≥ 1` and
`ε < η_T / 2^(wv)`.

## Main results

- `GXMSS.completePerKey_winternitz`, `GXMSS.complete_winternitz`: the per-key and joint bounds at
  the Winternitz encoding.
- `GXMSS.completePerKey_targetSum`, `GXMSS.complete_targetSum`: the per-key and joint bounds at the
  target-sum encoding.

## References

- Drake, Khovratovich, Kudinov and Wagner, *Hash-Based Multi-Signatures for Post-Quantum Ethereum*,
  [ePrint 2025/055](https://eprint.iacr.org/2025/055), Constructions 5 and 6, Lemmas 3, 5 and 7.
-/

public section

namespace GXMSS

open IncomparableEncoding ENNReal

variable {PP T X H M R Tweak : Type} {h w : ℕ}

/-- Lemma 3 of DKKW25 at the Winternitz encoding: for every generated key, epoch and message,
signing with `K` retries fails to produce a verifying signature with probability at most `0 ^ K`.
The bound is zero for `K ≥ 1` and one for `K = 0`. -/
theorem completePerKey_winternitz [SampleableType H] [SampleableType R] [DecidableEq H] {n₀ : ℕ}
    (hash : HashInstance PP T X H h w (n₀ + Winternitz.checksumWidth n₀ w))
    (p : Winternitz.Parameters PP M R (Fin (2 ^ h)) Tweak n₀ w) (K : ℕ) :
    (scheme hash (Winternitz.encoding p) K).CompletePerKey ProbCompRuntime.probComp (0 ^ K) :=
  completePerKey hash (Winternitz.encoding p) K 0
    ((errorAtMost_uniformSample_iff (Winternitz.encoding p) 0).1
      (Winternitz.errorAtMost_zero p ProbCompRuntime.probComp ($ᵗ R)
        (losslessSampler_probComp _)))

/-- The joint form of `completePerKey_winternitz`: key generation, signing and verification
together fail with probability at most `0 ^ K`. -/
theorem complete_winternitz [SampleableType H] [SampleableType R] [DecidableEq H] {n₀ : ℕ}
    (hash : HashInstance PP T X H h w (n₀ + Winternitz.checksumWidth n₀ w))
    (p : Winternitz.Parameters PP M R (Fin (2 ^ h)) Tweak n₀ w) (K : ℕ) :
    (scheme hash (Winternitz.encoding p) K).Complete ProbCompRuntime.probComp (0 ^ K) :=
  (completePerKey_winternitz hash p K).complete

/-- Lemma 3 of DKKW25 at the target-sum encoding: if the message hash is `ε`-uniform under the
uniform randomizer sampler, then for every generated key, epoch and message, signing with `K`
retries fails to produce a verifying signature with probability at most
`(ε + 1 - η_T / 2^(wv)) ^ K`. The bound is below one only when `K ≥ 1` and `ε < η_T / 2^(wv)`. -/
theorem completePerKey_targetSum [SampleableType H] [SampleableType R] [DecidableEq H]
    {v target : ℕ} (hash : HashInstance PP T X H h w v)
    (p : TargetSum.Parameters PP M R (Fin (2 ^ h)) Tweak v w target) (K : ℕ) (ε : ℝ≥0∞)
    (hε : p.thf.EpsilonUniform ProbCompRuntime.probComp ($ᵗ R) ε) :
    (scheme hash (TargetSum.encoding p) K).CompletePerKey ProbCompRuntime.probComp
      ((ε + TargetSum.uniformRejectionMass v w target) ^ K) :=
  completePerKey hash (TargetSum.encoding p) K _
    ((errorAtMost_uniformSample_iff (TargetSum.encoding p) _).1
      (TargetSum.errorAtMost p ProbCompRuntime.probComp ($ᵗ R) ε
        (losslessSampler_probComp _) hε))

/-- The joint form of `completePerKey_targetSum`: key generation, signing and verification
together fail with probability at most `(ε + 1 - η_T / 2^(wv)) ^ K`. -/
theorem complete_targetSum [SampleableType H] [SampleableType R] [DecidableEq H]
    {v target : ℕ} (hash : HashInstance PP T X H h w v)
    (p : TargetSum.Parameters PP M R (Fin (2 ^ h)) Tweak v w target) (K : ℕ) (ε : ℝ≥0∞)
    (hε : p.thf.EpsilonUniform ProbCompRuntime.probComp ($ᵗ R) ε) :
    (scheme hash (TargetSum.encoding p) K).Complete ProbCompRuntime.probComp
      ((ε + TargetSum.uniformRejectionMass v w target) ^ K) :=
  (completePerKey_targetSum hash p K ε hε).complete

end GXMSS
