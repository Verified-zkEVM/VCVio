/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import LatticeCrypto.MLDSA.SecurityMatrixNMA

/-!
# EUF-CMA of the explicit-matrix ML-DSA signature

`euf_cma_matrix_bounded` bounds the EUF-CMA advantage against `matrixSignature` in the
random-oracle model for `H` at any signing cap `maxAttempts`. FIPS 204 Appendix C permits
a cap subject to a specified minimum. The bound consists of the uniform-matrix Module-LWE and
SelfTargetMSIS advantages of the named reductions and the statistical loss
`FiatShamirWithAbort.cmaToNmaLossBounded`. The bad-key probability accounts only for
matrices without a unit entry. The proof needs no bound on the per-attempt abort probability.

The generic capped-loop reduction turns the CMA adversary into `simulatedEufNmaAdv`, which
answers signing queries with `simMatrix` and reprograms `H`. Then `nma_security_matrix` bounds
that adversary's EUF-NMA advantage. The simulator is perfect
(`identificationSchemeMatrix_perfectHVZK`), and a unit entry bounds commitment guessing
by `((2γ₂ + 1)/(2γ₁))^256` (`prEvent_commitMatrix_eq_le_ofReal`).

`euf_cma_mldsa44_bounded`, `euf_cma_mldsa65_bounded`, and `euf_cma_mldsa87_bounded`
specialize the capped-loop theorem to the FIPS 204 parameter sets and NTT. They use
the powers of two from `commitGuessing_mldsa44_lt` and `noUnitEntry_mldsa44_lt`
(and the corresponding lemmas for ML-DSA-65 and ML-DSA-87). The statements quantify
over primitives satisfying `Primitives.Laws`. Proof libraries do not import the native
`Extern` library, so `Extern/MLDSA/SecurityCMA.lean` states the corollaries at the FIPS 204
bundle `Concrete.concretePrimitives`.

`euf_cma_matrix` gives a second bound, whose loss does not depend on the cap, in the style of
Barbosa et al. (CRYPTO 2023, Theorems 3 and 4). It holds for the capped signer at every finite
`maxAttempts`, but it takes the abort probability as an assumption. It does not cover a signer
with no cap at all, which would need a separate termination argument and a comparison of the
capped and uncapped games. `p_abort`, with `0 ≤ p_abort < 1`, is a threshold on the probability
that one honest identification execution, with a fresh uniform challenge, aborts. `δ_abort` is an
assumed upper bound on the probability that key generation produces a key pair whose abort
probability exceeds that threshold, and the caller supplies it through `hAbortKeys`.

The theorems concern the Fiat-Shamir-with-aborts signature over the explicit-matrix identification
scheme, whose key generator draws the public matrix uniformly. They are not yet statements about the
FIPS 204 byte-level `fipsSign` and `fipsVerify`.
-/

public section

open OracleComp OracleSpec ENNReal
open LatticeCrypto

namespace MLDSA

section Generic

variable (p : Params) (prims : Primitives p) (nttOps : NTTRingOps)
  [DecidableEq prims.High] [NeZero p.gamma1]

/-- A good explicit-matrix key pair: the matrix has an entry whose inverse transform is a unit,
and one honest identification execution, with a fresh uniform challenge, aborts with probability
at most `p_abort`. -/
@[expose] def matrixGoodKey (p_abort : ℝ) (pk : MatrixPublicKey p prims) (sk : SecretKey p) :
    Prop :=
  pk.HasUnitEntry nttOps ∧
    Pr{let x ← (identificationSchemeMatrix p prims nttOps).honestExecution pk sk}[x = none] ≤
      ENNReal.ofReal p_abort

variable {M : Type} {maxAttempts : ℕ}

/-- **EUF-CMA of the capped explicit-matrix ML-DSA signature.** Against an adversary
making at most `qS` signing and `qH` hash queries, the bound is the sum of the
Module-LWE and SelfTargetMSIS advantages of the named reductions and the bounded
CMA-to-NMA loss at `ε = ((2γ₂ + 1)/(2γ₁))^256` and bad-key probability `δ_unit`.
A key is good when its matrix has a unit entry.

Signing stops after at most `maxAttempts` attempts. FIPS 204 Appendix C permits a cap subject to
a specified minimum. Because the loss grows with the cap, the theorem needs no bound on the abort
probability. `euf_cma_matrix` trades this for a cap-independent loss under an abort hypothesis.

`hUnit` is the caller's bound `δ_unit` on the probability that key generation outputs a matrix
without a unit entry. The primitives must satisfy `Primitives.Laws` at `nttOps`, and the
parameters must satisfy `2 * p.gamma1 < modulus`; perfect HVZK and the commitment bound use both.
The section instances `[DecidableEq prims.High]` and `[NeZero p.gamma1]` are needed by the
signature and the NMA reductions. The hash runtime needs `[DecidableEq M]`, and the
SelfTargetMSIS extractor uses the `Inhabited` commitment and response as defaults when the forger
returns `none`. The statement uses the explicit-matrix model. Byte-level FIPS 204 signing is
outside its scope. -/
theorem euf_cma_matrix_bounded [DecidableEq M]
    [Inhabited (Commitment p prims)] [Inhabited (Response p prims)]
    (laws : prims.Laws nttOps) (hq : 2 * p.gamma1 < modulus)
    (adv : SignatureAlg.UnforgeableAdversary (matrixSignature p prims nttOps M maxAttempts))
    (qS qH : ℕ) (δ_unit : ℝ) (hδ_unit : 0 ≤ δ_unit)
    (hUnit : Pr{let ks ← (matrixRelation p prims nttOps).gen}[¬ ks.1.HasUnitEntry nttOps] ≤
      ENNReal.ofReal δ_unit)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound M
      (S' := Option (Commitment p prims × Response p prims)) (oa := adv.main pk) qS qH) :
    SignatureAlg.unforgeableAdvantage (FiatShamirWithAbort.runtime M) adv ≤
      LearningWithErrors.advantage (NMA.mldsaMatrixMLWE p nttOps)
        (NMA.distinguisherBRom p prims nttOps (romMainOfMatrix p prims nttOps
          (FiatShamirWithAbort.simulatedEufNmaAdv (identificationSchemeMatrix p prims nttOps)
            (matrixRelation p prims nttOps) M maxAttempts (simMatrix p prims nttOps) adv))) +
      SelfTargetMSIS.advantage (NMA.extractorCRom p prims nttOps (romMainOfMatrix p prims nttOps
          (FiatShamirWithAbort.simulatedEufNmaAdv (identificationSchemeMatrix p prims nttOps)
            (matrixRelation p prims nttOps) M maxAttempts (simMatrix p prims nttOps) adv))) +
      ENNReal.ofReal (FiatShamirWithAbort.cmaToNmaLossBounded qS qH
        (((2 * p.gamma2 + 1 : ℕ) / (2 * p.gamma1 : ℕ) : ℝ) ^ ringDegree)
        1 0 δ_unit maxAttempts) := by
  refine (FiatShamirWithAbort.euf_cma_to_eufNma_of_good_hvzk_bounded_noAbort
    (identificationSchemeMatrix p prims nttOps) (matrixRelation p prims nttOps) M maxAttempts
    (simMatrix p prims nttOps) adv 0 le_rfl qS qH _ δ_unit (by positivity) hδ_unit
    (fun pk _ => pk.HasUnitEntry nttOps) hUnit ?_ ?_ hQ).trans
    (add_le_add_left (nma_security_matrix p prims nttOps _) _)
  · intro pk sk hrel _
    simpa only [ENNReal.ofReal_zero] using
      (IdenSchemeWithAbort.perfectHVZK_iff_hvzk_zero _ _).1
        (identificationSchemeMatrix_perfectHVZK p prims nttOps laws hq) pk sk hrel
  · exact fun pk sk hg cm =>
      prEvent_commitMatrix_eq_le_ofReal p prims nttOps laws hq pk sk hg cm

/-- **EUF-CMA with a cap-independent loss.** Let `adv` make at most `qS` signing
and `qH` hash queries, and let `B` and `C` be the Module-LWE and SelfTargetMSIS reductions of
`nma_security_matrix` run on the EUF-NMA adversary `simulatedEufNmaAdv … simMatrix adv`. Then

  `Adv^{EUF-CMA}(adv) ≤ Adv^{MLWE}(B) + Adv^{SelfTargetMSIS}(C) + L`,

where `L = cmaToNmaLoss qS qH ε p_abort 0 (δ_unit + δ_abort)` and
`ε = ((2γ₂ + 1)/(2γ₁))^256` is the commitment bound on keys with a unit entry.

The loss does not depend on `maxAttempts`, so the bound holds uniformly over every finite cap.
It does not cover a signer with no cap, which would need a separate termination argument and game
comparison. `euf_cma_matrix_bounded` gives a loss that grows with the cap and needs no abort
hypothesis.

The abort bound is a hypothesis. `p_abort`, with `0 ≤ p_abort < 1`, is a threshold on the
probability that one honest identification execution, with a fresh uniform challenge, aborts, and
`hAbortKeys` assumes that key generation produces a key pair above that threshold with probability
at most `δ_abort`. `hUnit` bounds the probability of a key without a unit entry by `δ_unit`. Both
`δ_unit` and `δ_abort` must be nonnegative.

The primitives must satisfy `Primitives.Laws` at `nttOps`, and the parameters must satisfy
`2 * p.gamma1 < modulus`; perfect HVZK and the commitment bound use both. The section instances
`[DecidableEq prims.High]` and `[NeZero p.gamma1]` are needed by the signature and the NMA
reductions. The hash runtime needs `[DecidableEq M]`, and the SelfTargetMSIS extractor uses the
`Inhabited` commitment and response as defaults when the forger returns `none`. -/
theorem euf_cma_matrix [DecidableEq M]
    [Inhabited (Commitment p prims)] [Inhabited (Response p prims)]
    (laws : prims.Laws nttOps) (hq : 2 * p.gamma1 < modulus)
    (adv : SignatureAlg.UnforgeableAdversary (matrixSignature p prims nttOps M maxAttempts))
    (qS qH : ℕ) (p_abort δ_unit δ_abort : ℝ)
    (hp₀ : 0 ≤ p_abort) (hp : p_abort < 1) (hδ_unit : 0 ≤ δ_unit) (hδ_abort : 0 ≤ δ_abort)
    (hUnit : Pr{let ks ← (matrixRelation p prims nttOps).gen}[¬ ks.1.HasUnitEntry nttOps] ≤
      ENNReal.ofReal δ_unit)
    (hAbortKeys : Pr{let ks ← (matrixRelation p prims nttOps).gen}[¬(Pr{let x ←
      ((identificationSchemeMatrix p prims nttOps).honestExecution ks.1 ks.2)}[x = none] ≤
        ENNReal.ofReal p_abort)] ≤ ENNReal.ofReal δ_abort)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound M
      (S' := Option (Commitment p prims × Response p prims)) (oa := adv.main pk) qS qH) :
    SignatureAlg.unforgeableAdvantage (FiatShamirWithAbort.runtime M) adv ≤
      LearningWithErrors.advantage (NMA.mldsaMatrixMLWE p nttOps)
        (NMA.distinguisherBRom p prims nttOps (romMainOfMatrix p prims nttOps
          (FiatShamirWithAbort.simulatedEufNmaAdv (identificationSchemeMatrix p prims nttOps)
            (matrixRelation p prims nttOps) M maxAttempts (simMatrix p prims nttOps) adv))) +
      SelfTargetMSIS.advantage (NMA.extractorCRom p prims nttOps (romMainOfMatrix p prims nttOps
          (FiatShamirWithAbort.simulatedEufNmaAdv (identificationSchemeMatrix p prims nttOps)
            (matrixRelation p prims nttOps) M maxAttempts (simMatrix p prims nttOps) adv))) +
      ENNReal.ofReal (FiatShamirWithAbort.cmaToNmaLoss qS qH
        (((2 * p.gamma2 + 1 : ℕ) / (2 * p.gamma1 : ℕ) : ℝ) ^ ringDegree) p_abort 0
        (δ_unit + δ_abort) hp) := by
  refine (FiatShamirWithAbort.euf_cma_to_eufNma_of_good_hvzk
    (identificationSchemeMatrix p prims nttOps) (matrixRelation p prims nttOps) M maxAttempts
    (simMatrix p prims nttOps) adv 0 le_rfl qS qH _ p_abort (δ_unit + δ_abort) (by positivity)
    (add_nonneg hδ_unit hδ_abort) hp₀ hp (matrixGoodKey p prims nttOps p_abort)
    ?_ ?_ ?_ ?_ hQ).trans (add_le_add_left (nma_security_matrix p prims nttOps _) _)
  · simp only [matrixGoodKey, not_and_or]
    refine (prEvent_or_le _ _ _).trans ?_
    rw [ENNReal.ofReal_add hδ_unit hδ_abort]
    exact add_le_add hUnit hAbortKeys
  · intro pk sk hrel _
    simpa only [ENNReal.ofReal_zero] using
      (IdenSchemeWithAbort.perfectHVZK_iff_hvzk_zero _ _).1
        (identificationSchemeMatrix_perfectHVZK p prims nttOps laws hq) pk sk hrel
  · exact fun pk sk hg cm =>
      prEvent_commitMatrix_eq_le_ofReal p prims nttOps laws hq pk sk hg.1 cm
  · exact fun _ _ hg => hg.2

end Generic

/-! ## FIPS 204 parameter sets -/

section ParameterSets

open Concrete

/-- **EUF-CMA of capped explicit-matrix ML-DSA-44.** `euf_cma_matrix_bounded` at
ML-DSA-44 with the FIPS 204 NTT and any primitives satisfying `Primitives.Laws`.
The loss uses `maxAttempts`, commitment bound `2^-117`, and bad-key probability
`2^-239`. -/
theorem euf_cma_mldsa44_bounded (prims : Primitives mldsa44) [DecidableEq prims.High] {M : Type}
    {maxAttempts : ℕ} [DecidableEq M]
    [Inhabited (Commitment mldsa44 prims)] [Inhabited (Response mldsa44 prims)]
    (laws : prims.Laws concreteNTTRingOps)
    (adv : SignatureAlg.UnforgeableAdversary
      (matrixSignature mldsa44 prims concreteNTTRingOps M maxAttempts))
    (qS qH : ℕ)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound M
      (S' := Option (Commitment mldsa44 prims × Response mldsa44 prims))
      (oa := adv.main pk) qS qH) :
    SignatureAlg.unforgeableAdvantage (FiatShamirWithAbort.runtime M) adv ≤
      LearningWithErrors.advantage (NMA.mldsaMatrixMLWE mldsa44 concreteNTTRingOps)
        (NMA.distinguisherBRom mldsa44 prims concreteNTTRingOps
          (romMainOfMatrix mldsa44 prims concreteNTTRingOps
            (FiatShamirWithAbort.simulatedEufNmaAdv
              (identificationSchemeMatrix mldsa44 prims concreteNTTRingOps)
              (matrixRelation mldsa44 prims concreteNTTRingOps) M maxAttempts
              (simMatrix mldsa44 prims concreteNTTRingOps) adv))) +
      SelfTargetMSIS.advantage (NMA.extractorCRom mldsa44 prims concreteNTTRingOps
          (romMainOfMatrix mldsa44 prims concreteNTTRingOps
            (FiatShamirWithAbort.simulatedEufNmaAdv
              (identificationSchemeMatrix mldsa44 prims concreteNTTRingOps)
              (matrixRelation mldsa44 prims concreteNTTRingOps) M maxAttempts
              (simMatrix mldsa44 prims concreteNTTRingOps) adv))) +
      ENNReal.ofReal (FiatShamirWithAbort.cmaToNmaLossBounded qS qH ((2 : ℝ) ^ 117)⁻¹ 1 0
        ((2 : ℝ) ^ 239)⁻¹ maxAttempts) :=
  (euf_cma_matrix_bounded mldsa44 prims concreteNTTRingOps laws (by decide) adv qS qH
    ((2 : ℝ) ^ 239)⁻¹ (by positivity)
    ((prEvent_matrixRelation_not_hasUnitEntry_le_ofReal mldsa44 prims).trans
      (ENNReal.ofReal_le_ofReal noUnitEntry_mldsa44_lt.le)) hQ).trans
    (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (FiatShamirWithAbort.cmaToNmaLossBounded_mono
      qS qH maxAttempts (by norm_num) commitGuessing_mldsa44_lt.le le_rfl le_rfl)))

/-- **EUF-CMA at ML-DSA-44.** `euf_cma_matrix` at the ML-DSA-44 parameters and the FIPS 204 NTT,
for any primitives satisfying `Primitives.Laws`. The commitment bound is replaced by `2^-117`
(`commitGuessing_mldsa44_lt`) and the probability of a key without a unit entry by `2^-239`
(`noUnitEntry_mldsa44_lt`). The abort bound remains a hypothesis: `p_abort` is a threshold on the
abort probability of one honest identification execution, and `hAbortKeys` assumes that key
generation produces a key pair above that threshold with probability at most `δ_abort`. -/
theorem euf_cma_mldsa44 (prims : Primitives mldsa44) [DecidableEq prims.High] {M : Type}
    {maxAttempts : ℕ} [DecidableEq M]
    [Inhabited (Commitment mldsa44 prims)] [Inhabited (Response mldsa44 prims)]
    (laws : prims.Laws concreteNTTRingOps)
    (adv : SignatureAlg.UnforgeableAdversary
      (matrixSignature mldsa44 prims concreteNTTRingOps M maxAttempts))
    (qS qH : ℕ) (p_abort δ_abort : ℝ) (hp₀ : 0 ≤ p_abort) (hp : p_abort < 1)
    (hδ_abort : 0 ≤ δ_abort)
    (hAbortKeys : Pr{let ks ← (matrixRelation mldsa44 prims concreteNTTRingOps).gen}[¬(Pr{let x ←
      ((identificationSchemeMatrix mldsa44 prims
        concreteNTTRingOps).honestExecution ks.1 ks.2)}[x = none] ≤ ENNReal.ofReal p_abort)] ≤
      ENNReal.ofReal δ_abort)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound M
      (S' := Option (Commitment mldsa44 prims × Response mldsa44 prims))
      (oa := adv.main pk) qS qH) :
    SignatureAlg.unforgeableAdvantage (FiatShamirWithAbort.runtime M) adv ≤
      LearningWithErrors.advantage (NMA.mldsaMatrixMLWE mldsa44 concreteNTTRingOps)
        (NMA.distinguisherBRom mldsa44 prims concreteNTTRingOps
          (romMainOfMatrix mldsa44 prims concreteNTTRingOps
            (FiatShamirWithAbort.simulatedEufNmaAdv
              (identificationSchemeMatrix mldsa44 prims concreteNTTRingOps)
              (matrixRelation mldsa44 prims concreteNTTRingOps) M maxAttempts
              (simMatrix mldsa44 prims concreteNTTRingOps) adv))) +
      SelfTargetMSIS.advantage (NMA.extractorCRom mldsa44 prims concreteNTTRingOps
          (romMainOfMatrix mldsa44 prims concreteNTTRingOps
            (FiatShamirWithAbort.simulatedEufNmaAdv
              (identificationSchemeMatrix mldsa44 prims concreteNTTRingOps)
              (matrixRelation mldsa44 prims concreteNTTRingOps) M maxAttempts
              (simMatrix mldsa44 prims concreteNTTRingOps) adv))) +
      ENNReal.ofReal (FiatShamirWithAbort.cmaToNmaLoss qS qH ((2 : ℝ) ^ 117)⁻¹ p_abort 0
        (((2 : ℝ) ^ 239)⁻¹ + δ_abort) hp) :=
  (euf_cma_matrix mldsa44 prims concreteNTTRingOps laws (by decide) adv qS qH p_abort
    ((2 : ℝ) ^ 239)⁻¹ δ_abort hp₀ hp (by positivity) hδ_abort
    ((prEvent_matrixRelation_not_hasUnitEntry_le_ofReal mldsa44 prims).trans
      (ENNReal.ofReal_le_ofReal noUnitEntry_mldsa44_lt.le)) hAbortKeys hQ).trans
    (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (FiatShamirWithAbort.cmaToNmaLoss_mono qS qH hp
      commitGuessing_mldsa44_lt.le le_rfl le_rfl)))

/-- **EUF-CMA of capped explicit-matrix ML-DSA-65.** `euf_cma_matrix_bounded` at
ML-DSA-65 with the FIPS 204 NTT and any primitives satisfying `Primitives.Laws`.
The loss uses `maxAttempts`, commitment bound `2^-256`, and bad-key probability
`2^-449`. -/
theorem euf_cma_mldsa65_bounded (prims : Primitives mldsa65) [DecidableEq prims.High] {M : Type}
    {maxAttempts : ℕ} [DecidableEq M]
    [Inhabited (Commitment mldsa65 prims)] [Inhabited (Response mldsa65 prims)]
    (laws : prims.Laws concreteNTTRingOps)
    (adv : SignatureAlg.UnforgeableAdversary
      (matrixSignature mldsa65 prims concreteNTTRingOps M maxAttempts))
    (qS qH : ℕ)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound M
      (S' := Option (Commitment mldsa65 prims × Response mldsa65 prims))
      (oa := adv.main pk) qS qH) :
    SignatureAlg.unforgeableAdvantage (FiatShamirWithAbort.runtime M) adv ≤
      LearningWithErrors.advantage (NMA.mldsaMatrixMLWE mldsa65 concreteNTTRingOps)
        (NMA.distinguisherBRom mldsa65 prims concreteNTTRingOps
          (romMainOfMatrix mldsa65 prims concreteNTTRingOps
            (FiatShamirWithAbort.simulatedEufNmaAdv
              (identificationSchemeMatrix mldsa65 prims concreteNTTRingOps)
              (matrixRelation mldsa65 prims concreteNTTRingOps) M maxAttempts
              (simMatrix mldsa65 prims concreteNTTRingOps) adv))) +
      SelfTargetMSIS.advantage (NMA.extractorCRom mldsa65 prims concreteNTTRingOps
          (romMainOfMatrix mldsa65 prims concreteNTTRingOps
            (FiatShamirWithAbort.simulatedEufNmaAdv
              (identificationSchemeMatrix mldsa65 prims concreteNTTRingOps)
              (matrixRelation mldsa65 prims concreteNTTRingOps) M maxAttempts
              (simMatrix mldsa65 prims concreteNTTRingOps) adv))) +
      ENNReal.ofReal (FiatShamirWithAbort.cmaToNmaLossBounded qS qH ((2 : ℝ) ^ 256)⁻¹ 1 0
        ((2 : ℝ) ^ 449)⁻¹ maxAttempts) :=
  (euf_cma_matrix_bounded mldsa65 prims concreteNTTRingOps laws (by decide) adv qS qH
    ((2 : ℝ) ^ 449)⁻¹ (by positivity)
    ((prEvent_matrixRelation_not_hasUnitEntry_le_ofReal mldsa65 prims).trans
      (ENNReal.ofReal_le_ofReal noUnitEntry_mldsa65_lt.le)) hQ).trans
    (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (FiatShamirWithAbort.cmaToNmaLossBounded_mono
      qS qH maxAttempts (by norm_num) commitGuessing_mldsa65_lt.le le_rfl le_rfl)))

/-- **EUF-CMA at ML-DSA-65.** `euf_cma_matrix` at the ML-DSA-65 parameters and the FIPS 204 NTT,
for any primitives satisfying `Primitives.Laws`. The commitment bound is replaced by `2^-256`
(`commitGuessing_mldsa65_lt`) and the probability of a key without a unit entry by `2^-449`
(`noUnitEntry_mldsa65_lt`). The abort bound remains a hypothesis: `p_abort` is a threshold on the
abort probability of one honest identification execution, and `hAbortKeys` assumes that key
generation produces a key pair above that threshold with probability at most `δ_abort`. -/
theorem euf_cma_mldsa65 (prims : Primitives mldsa65) [DecidableEq prims.High] {M : Type}
    {maxAttempts : ℕ} [DecidableEq M]
    [Inhabited (Commitment mldsa65 prims)] [Inhabited (Response mldsa65 prims)]
    (laws : prims.Laws concreteNTTRingOps)
    (adv : SignatureAlg.UnforgeableAdversary
      (matrixSignature mldsa65 prims concreteNTTRingOps M maxAttempts))
    (qS qH : ℕ) (p_abort δ_abort : ℝ) (hp₀ : 0 ≤ p_abort) (hp : p_abort < 1)
    (hδ_abort : 0 ≤ δ_abort)
    (hAbortKeys : Pr{let ks ← (matrixRelation mldsa65 prims concreteNTTRingOps).gen}[¬(Pr{let x ←
      ((identificationSchemeMatrix mldsa65 prims
        concreteNTTRingOps).honestExecution ks.1 ks.2)}[x = none] ≤ ENNReal.ofReal p_abort)] ≤
      ENNReal.ofReal δ_abort)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound M
      (S' := Option (Commitment mldsa65 prims × Response mldsa65 prims))
      (oa := adv.main pk) qS qH) :
    SignatureAlg.unforgeableAdvantage (FiatShamirWithAbort.runtime M) adv ≤
      LearningWithErrors.advantage (NMA.mldsaMatrixMLWE mldsa65 concreteNTTRingOps)
        (NMA.distinguisherBRom mldsa65 prims concreteNTTRingOps
          (romMainOfMatrix mldsa65 prims concreteNTTRingOps
            (FiatShamirWithAbort.simulatedEufNmaAdv
              (identificationSchemeMatrix mldsa65 prims concreteNTTRingOps)
              (matrixRelation mldsa65 prims concreteNTTRingOps) M maxAttempts
              (simMatrix mldsa65 prims concreteNTTRingOps) adv))) +
      SelfTargetMSIS.advantage (NMA.extractorCRom mldsa65 prims concreteNTTRingOps
          (romMainOfMatrix mldsa65 prims concreteNTTRingOps
            (FiatShamirWithAbort.simulatedEufNmaAdv
              (identificationSchemeMatrix mldsa65 prims concreteNTTRingOps)
              (matrixRelation mldsa65 prims concreteNTTRingOps) M maxAttempts
              (simMatrix mldsa65 prims concreteNTTRingOps) adv))) +
      ENNReal.ofReal (FiatShamirWithAbort.cmaToNmaLoss qS qH ((2 : ℝ) ^ 256)⁻¹ p_abort 0
        (((2 : ℝ) ^ 449)⁻¹ + δ_abort) hp) :=
  (euf_cma_matrix mldsa65 prims concreteNTTRingOps laws (by decide) adv qS qH p_abort
    ((2 : ℝ) ^ 449)⁻¹ δ_abort hp₀ hp (by positivity) hδ_abort
    ((prEvent_matrixRelation_not_hasUnitEntry_le_ofReal mldsa65 prims).trans
      (ENNReal.ofReal_le_ofReal noUnitEntry_mldsa65_lt.le)) hAbortKeys hQ).trans
    (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (FiatShamirWithAbort.cmaToNmaLoss_mono qS qH hp
      commitGuessing_mldsa65_lt.le le_rfl le_rfl)))

/-- **EUF-CMA of capped explicit-matrix ML-DSA-87.** `euf_cma_matrix_bounded` at
ML-DSA-87 with the FIPS 204 NTT and any primitives satisfying `Primitives.Laws`.
The loss uses `maxAttempts`, commitment bound `2^-256`, and bad-key probability
`2^-839`. -/
theorem euf_cma_mldsa87_bounded (prims : Primitives mldsa87) [DecidableEq prims.High] {M : Type}
    {maxAttempts : ℕ} [DecidableEq M]
    [Inhabited (Commitment mldsa87 prims)] [Inhabited (Response mldsa87 prims)]
    (laws : prims.Laws concreteNTTRingOps)
    (adv : SignatureAlg.UnforgeableAdversary
      (matrixSignature mldsa87 prims concreteNTTRingOps M maxAttempts))
    (qS qH : ℕ)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound M
      (S' := Option (Commitment mldsa87 prims × Response mldsa87 prims))
      (oa := adv.main pk) qS qH) :
    SignatureAlg.unforgeableAdvantage (FiatShamirWithAbort.runtime M) adv ≤
      LearningWithErrors.advantage (NMA.mldsaMatrixMLWE mldsa87 concreteNTTRingOps)
        (NMA.distinguisherBRom mldsa87 prims concreteNTTRingOps
          (romMainOfMatrix mldsa87 prims concreteNTTRingOps
            (FiatShamirWithAbort.simulatedEufNmaAdv
              (identificationSchemeMatrix mldsa87 prims concreteNTTRingOps)
              (matrixRelation mldsa87 prims concreteNTTRingOps) M maxAttempts
              (simMatrix mldsa87 prims concreteNTTRingOps) adv))) +
      SelfTargetMSIS.advantage (NMA.extractorCRom mldsa87 prims concreteNTTRingOps
          (romMainOfMatrix mldsa87 prims concreteNTTRingOps
            (FiatShamirWithAbort.simulatedEufNmaAdv
              (identificationSchemeMatrix mldsa87 prims concreteNTTRingOps)
              (matrixRelation mldsa87 prims concreteNTTRingOps) M maxAttempts
              (simMatrix mldsa87 prims concreteNTTRingOps) adv))) +
      ENNReal.ofReal (FiatShamirWithAbort.cmaToNmaLossBounded qS qH ((2 : ℝ) ^ 256)⁻¹ 1 0
        ((2 : ℝ) ^ 839)⁻¹ maxAttempts) :=
  (euf_cma_matrix_bounded mldsa87 prims concreteNTTRingOps laws (by decide) adv qS qH
    ((2 : ℝ) ^ 839)⁻¹ (by positivity)
    ((prEvent_matrixRelation_not_hasUnitEntry_le_ofReal mldsa87 prims).trans
      (ENNReal.ofReal_le_ofReal noUnitEntry_mldsa87_lt.le)) hQ).trans
    (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (FiatShamirWithAbort.cmaToNmaLossBounded_mono
      qS qH maxAttempts (by norm_num) commitGuessing_mldsa87_lt.le le_rfl le_rfl)))

/-- **EUF-CMA at ML-DSA-87.** `euf_cma_matrix` at the ML-DSA-87 parameters and the FIPS 204 NTT,
for any primitives satisfying `Primitives.Laws`. The commitment bound is replaced by `2^-256`
(`commitGuessing_mldsa87_lt`) and the probability of a key without a unit entry by `2^-839`
(`noUnitEntry_mldsa87_lt`). The abort bound remains a hypothesis: `p_abort` is a threshold on the
abort probability of one honest identification execution, and `hAbortKeys` assumes that key
generation produces a key pair above that threshold with probability at most `δ_abort`. -/
theorem euf_cma_mldsa87 (prims : Primitives mldsa87) [DecidableEq prims.High] {M : Type}
    {maxAttempts : ℕ} [DecidableEq M]
    [Inhabited (Commitment mldsa87 prims)] [Inhabited (Response mldsa87 prims)]
    (laws : prims.Laws concreteNTTRingOps)
    (adv : SignatureAlg.UnforgeableAdversary
      (matrixSignature mldsa87 prims concreteNTTRingOps M maxAttempts))
    (qS qH : ℕ) (p_abort δ_abort : ℝ) (hp₀ : 0 ≤ p_abort) (hp : p_abort < 1)
    (hδ_abort : 0 ≤ δ_abort)
    (hAbortKeys : Pr{let ks ← (matrixRelation mldsa87 prims concreteNTTRingOps).gen}[¬(Pr{let x ←
      ((identificationSchemeMatrix mldsa87 prims
        concreteNTTRingOps).honestExecution ks.1 ks.2)}[x = none] ≤ ENNReal.ofReal p_abort)] ≤
      ENNReal.ofReal δ_abort)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound M
      (S' := Option (Commitment mldsa87 prims × Response mldsa87 prims))
      (oa := adv.main pk) qS qH) :
    SignatureAlg.unforgeableAdvantage (FiatShamirWithAbort.runtime M) adv ≤
      LearningWithErrors.advantage (NMA.mldsaMatrixMLWE mldsa87 concreteNTTRingOps)
        (NMA.distinguisherBRom mldsa87 prims concreteNTTRingOps
          (romMainOfMatrix mldsa87 prims concreteNTTRingOps
            (FiatShamirWithAbort.simulatedEufNmaAdv
              (identificationSchemeMatrix mldsa87 prims concreteNTTRingOps)
              (matrixRelation mldsa87 prims concreteNTTRingOps) M maxAttempts
              (simMatrix mldsa87 prims concreteNTTRingOps) adv))) +
      SelfTargetMSIS.advantage (NMA.extractorCRom mldsa87 prims concreteNTTRingOps
          (romMainOfMatrix mldsa87 prims concreteNTTRingOps
            (FiatShamirWithAbort.simulatedEufNmaAdv
              (identificationSchemeMatrix mldsa87 prims concreteNTTRingOps)
              (matrixRelation mldsa87 prims concreteNTTRingOps) M maxAttempts
              (simMatrix mldsa87 prims concreteNTTRingOps) adv))) +
      ENNReal.ofReal (FiatShamirWithAbort.cmaToNmaLoss qS qH ((2 : ℝ) ^ 256)⁻¹ p_abort 0
        (((2 : ℝ) ^ 839)⁻¹ + δ_abort) hp) :=
  (euf_cma_matrix mldsa87 prims concreteNTTRingOps laws (by decide) adv qS qH p_abort
    ((2 : ℝ) ^ 839)⁻¹ δ_abort hp₀ hp (by positivity) hδ_abort
    ((prEvent_matrixRelation_not_hasUnitEntry_le_ofReal mldsa87 prims).trans
      (ENNReal.ofReal_le_ofReal noUnitEntry_mldsa87_lt.le)) hAbortKeys hQ).trans
    (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (FiatShamirWithAbort.cmaToNmaLoss_mono qS qH hp
      commitGuessing_mldsa87_lt.le le_rfl le_rfl)))

end ParameterSets

end MLDSA
