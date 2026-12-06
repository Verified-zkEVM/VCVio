/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import LatticeCrypto.MLDSA.SecurityCMA
public import Extern.MLDSA.Laws

/-!
# EUF-CMA of the explicit-matrix signature at ML-DSA-65

This example applies `euf_cma_mldsa65` to the concrete FIPS 204 primitives through ordinary
imports, discharging `Primitives.Laws` with `Concrete.concretePrimitives_laws`. The abort
threshold `p_abort` for one honest identification execution and the assumed upper bound
`δ_abort` on the probability of a key pair above that threshold stay hypotheses.
-/

public section

open OracleComp OracleSpec ENNReal
open LatticeCrypto

namespace MLDSA.SecurityCMATest

open Concrete

local notation "prims" => concretePrimitives mldsa65

noncomputable local instance : DecidableEq (concretePrimitives mldsa65).High :=
  inferInstanceAs (DecidableEq Rq)

noncomputable local instance : Inhabited (Commitment mldsa65 prims) :=
  ⟨Vector.replicate _ (0 : Rq)⟩

noncomputable local instance : Inhabited (Response mldsa65 prims) :=
  ⟨(0, Vector.replicate _ (Vector.replicate _ false))⟩

/-- Every EUF-CMA adversary of the explicit-matrix ML-DSA-65 signature with at most `qS` signing
and `qH` hash queries is bounded by the uniform-matrix MLWE and SelfTargetMSIS advantages of the
reductions plus the CMA-to-NMA loss at `ε = 2^-256` and `δ = 2^-449 + δ_abort`. -/
theorem mldsa65_euf_cma {M : Type} [DecidableEq M] {maxAttempts : ℕ}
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
  euf_cma_mldsa65 prims (concretePrimitives_laws _ (Or.inr (Or.inl rfl))) adv qS qH p_abort
    δ_abort hp₀ hp hδ_abort hAbortKeys hQ

end MLDSA.SecurityCMATest
