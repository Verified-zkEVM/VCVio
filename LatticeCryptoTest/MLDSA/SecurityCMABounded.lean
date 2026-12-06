/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import LatticeCrypto.MLDSA.SecurityCMA
public import Extern.MLDSA.Laws

/-!
# EUF-CMA of capped explicit-matrix ML-DSA-65

This example applies `euf_cma_mldsa65_bounded` through ordinary imports at a signing cap of
814 attempts. It supplies the laws for the concrete FIPS 204 primitives and the adversary's
query bound. The numerical tests check the bounded statistical losses at all three parameter
sets for `qS = 2^64`, `qH = 2^128`, and a cap of 814 attempts.
-/

public section

open OracleComp OracleSpec ENNReal
open LatticeCrypto

namespace MLDSA.SecurityCMABoundedTest

open Concrete

local notation "prims" => concretePrimitives mldsa65

noncomputable local instance : DecidableEq (concretePrimitives mldsa65).High :=
  inferInstanceAs (DecidableEq Rq)

noncomputable local instance : Inhabited (Commitment mldsa65 prims) :=
  ⟨Vector.replicate _ (0 : Rq)⟩

noncomputable local instance : Inhabited (Response mldsa65 prims) :=
  ⟨(0, Vector.replicate _ (Vector.replicate _ false))⟩

example {M : Type} [DecidableEq M]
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
  euf_cma_mldsa65_bounded prims (concretePrimitives_laws _ (Or.inr (Or.inl rfl))) adv qS qH hQ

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
