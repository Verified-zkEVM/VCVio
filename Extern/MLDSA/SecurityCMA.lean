/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import LatticeCrypto.MLDSA.SecurityCMA
public import Extern.MLDSA.Laws

/-!
# EUF-CMA at the FIPS 204 primitives

`LatticeCrypto.MLDSA.SecurityCMA` states EUF-CMA of the explicit-matrix signature for any
primitives satisfying `Primitives.Laws`. This module states the same corollaries at
`concretePrimitives`, with the laws discharged by `concretePrimitives_laws`. A caller of the
capped-loop versions `euf_cma_mldsa{44,65,87}_bounded` supplies only the adversary's query
budget. A caller of the cap-independent versions `euf_cma_mldsa{44,65,87}` also supplies the
abort hypothesis. Proof libraries may not import `Extern`, so these corollaries live here.

The module also fixes the instances the statements need at the concrete primitives: decidable
equality of the high-bits type, and default commitment and response values that the extractor
returns when the forger outputs `none`.
-/

public section

open OracleComp OracleSpec ENNReal
open LatticeCrypto

namespace MLDSA.Concrete

/-- Decidable equality of the high-bits type of the FIPS 204 primitives, which is `Rq`. -/
noncomputable instance (p : Params) : DecidableEq (concretePrimitives p).High :=
  inferInstanceAs (DecidableEq Rq)

/-- The default commitment, all zero, which the extractor returns when the forger outputs
`none`. -/
noncomputable instance (p : Params) : Inhabited (Commitment p (concretePrimitives p)) :=
  ⟨Vector.replicate _ (0 : Rq)⟩

/-- The default response, a zero vector with an all-false hint, which the extractor returns
when the forger outputs `none`. -/
noncomputable instance (p : Params) : Inhabited (Response p (concretePrimitives p)) :=
  ⟨(0, Vector.replicate _ (Vector.replicate _ false))⟩

section

local notation "prims" => concretePrimitives mldsa44

/-- `MLDSA.euf_cma_mldsa44` at the FIPS 204 primitives `concretePrimitives mldsa44`, with
`Primitives.Laws` discharged by `concretePrimitives_laws`. -/
theorem euf_cma_mldsa44 {M : Type}
    {maxAttempts : ℕ} [DecidableEq M]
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
  _root_.MLDSA.euf_cma_mldsa44 prims
    (concretePrimitives_laws _ (Or.inl rfl))
    adv qS qH p_abort δ_abort hp₀ hp hδ_abort hAbortKeys hQ

end

section

local notation "prims" => concretePrimitives mldsa65

/-- `MLDSA.euf_cma_mldsa65` at the FIPS 204 primitives `concretePrimitives mldsa65`, with
`Primitives.Laws` discharged by `concretePrimitives_laws`. -/
theorem euf_cma_mldsa65 {M : Type}
    {maxAttempts : ℕ} [DecidableEq M]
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
  _root_.MLDSA.euf_cma_mldsa65 prims
    (concretePrimitives_laws _ (Or.inr (Or.inl rfl)))
    adv qS qH p_abort δ_abort hp₀ hp hδ_abort hAbortKeys hQ

end

section

local notation "prims" => concretePrimitives mldsa87

/-- `MLDSA.euf_cma_mldsa87` at the FIPS 204 primitives `concretePrimitives mldsa87`, with
`Primitives.Laws` discharged by `concretePrimitives_laws`. -/
theorem euf_cma_mldsa87 {M : Type}
    {maxAttempts : ℕ} [DecidableEq M]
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
  _root_.MLDSA.euf_cma_mldsa87 prims
    (concretePrimitives_laws _ (Or.inr (Or.inr rfl)))
    adv qS qH p_abort δ_abort hp₀ hp hδ_abort hAbortKeys hQ

end

section

local notation "prims" => concretePrimitives mldsa44

/-- `MLDSA.euf_cma_mldsa44_bounded` at the FIPS 204 primitives `concretePrimitives mldsa44`, with
`Primitives.Laws` discharged by `concretePrimitives_laws`. -/
theorem euf_cma_mldsa44_bounded {M : Type}
    {maxAttempts : ℕ} [DecidableEq M]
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
  _root_.MLDSA.euf_cma_mldsa44_bounded prims
    (concretePrimitives_laws _ (Or.inl rfl))
    adv qS qH hQ

end

section

local notation "prims" => concretePrimitives mldsa65

/-- `MLDSA.euf_cma_mldsa65_bounded` at the FIPS 204 primitives `concretePrimitives mldsa65`, with
`Primitives.Laws` discharged by `concretePrimitives_laws`. -/
theorem euf_cma_mldsa65_bounded {M : Type}
    {maxAttempts : ℕ} [DecidableEq M]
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
  _root_.MLDSA.euf_cma_mldsa65_bounded prims
    (concretePrimitives_laws _ (Or.inr (Or.inl rfl)))
    adv qS qH hQ

end

section

local notation "prims" => concretePrimitives mldsa87

/-- `MLDSA.euf_cma_mldsa87_bounded` at the FIPS 204 primitives `concretePrimitives mldsa87`, with
`Primitives.Laws` discharged by `concretePrimitives_laws`. -/
theorem euf_cma_mldsa87_bounded {M : Type}
    {maxAttempts : ℕ} [DecidableEq M]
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
  _root_.MLDSA.euf_cma_mldsa87_bounded prims
    (concretePrimitives_laws _ (Or.inr (Or.inr rfl)))
    adv qS qH hQ

end

end MLDSA.Concrete
