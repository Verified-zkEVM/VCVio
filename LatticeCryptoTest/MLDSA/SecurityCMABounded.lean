/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import LatticeCrypto.MLDSA.SecurityCMA
public import Extern.MLDSA.SecurityCMA

/-!
# EUF-CMA of capped explicit-matrix ML-DSA-65

This example applies `Concrete.euf_cma_mldsa65_bounded`, the corollary at the concrete FIPS 204
primitives, through ordinary imports at a signing cap of 814 attempts. It supplies only the
adversary's query bound. The numerical tests check the bounded statistical losses at all three
parameter sets for `qS = 2^64`, `qH = 2^128`, and a cap of 814 attempts.
-/

public section

open OracleComp OracleSpec ENNReal
open LatticeCrypto

namespace MLDSA.SecurityCMABoundedTest

open Concrete

local notation "prims" => concretePrimitives mldsa65

/-- Every EUF-CMA adversary of the explicit-matrix ML-DSA-65 signature, with signing capped at 814
attempts and at most `qS` signing and `qH` hash queries, is bounded by the uniform-matrix MLWE and
SelfTargetMSIS advantages of the reductions plus the capped-loop loss at `ε = 2^-256` and
`δ = 2^-449`. No abort hypothesis is needed. -/
theorem mldsa65_euf_cma_bounded {M : Type} [DecidableEq M]
    (adv : SignatureAlg.UnforgeableAdversary
      (matrixSignature mldsa65 prims concreteNTTRingOps M 814))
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
              (matrixRelation mldsa65 prims concreteNTTRingOps) M 814
              (simMatrix mldsa65 prims concreteNTTRingOps) adv))) +
      SelfTargetMSIS.advantage (NMA.extractorCRom mldsa65 prims concreteNTTRingOps
          (romMainOfMatrix mldsa65 prims concreteNTTRingOps
            (FiatShamirWithAbort.simulatedEufNmaAdv
              (identificationSchemeMatrix mldsa65 prims concreteNTTRingOps)
              (matrixRelation mldsa65 prims concreteNTTRingOps) M 814
              (simMatrix mldsa65 prims concreteNTTRingOps) adv))) +
      ENNReal.ofReal (FiatShamirWithAbort.cmaToNmaLossBounded qS qH ((2 : ℝ) ^ 256)⁻¹ 1 0
        ((2 : ℝ) ^ 449)⁻¹ 814) :=
  Concrete.euf_cma_mldsa65_bounded adv qS qH hQ

open FiatShamirWithAbort

example :
    (2 : ℝ) ^ 85 < cmaToNmaLossBounded (2 ^ 64) (2 ^ 128) ((2 : ℝ) ^ 117)⁻¹ 1 0
      ((2 : ℝ) ^ 239)⁻¹ 814 := by
  norm_num [cmaToNmaLossBounded_one]

set_option exponentiation.threshold 449 in
example :
    cmaToNmaLossBounded (2 ^ 64) (2 ^ 128) ((2 : ℝ) ^ 256)⁻¹ 1 0
      ((2 : ℝ) ^ 449)⁻¹ 814 < ((2 : ℝ) ^ 53)⁻¹ := by
  norm_num [cmaToNmaLossBounded_one]

set_option exponentiation.threshold 839 in
example :
    cmaToNmaLossBounded (2 ^ 64) (2 ^ 128) ((2 : ℝ) ^ 256)⁻¹ 1 0
      ((2 : ℝ) ^ 839)⁻¹ 814 < ((2 : ℝ) ^ 53)⁻¹ := by
  norm_num [cmaToNmaLossBounded_one]

end MLDSA.SecurityCMABoundedTest
