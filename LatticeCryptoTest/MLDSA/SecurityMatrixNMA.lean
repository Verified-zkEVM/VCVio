/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import LatticeCrypto.MLDSA.SecurityMatrixNMA
public import Extern.MLDSA.Instance

/-!
# EUF-NMA of the explicit-matrix signature at ML-DSA-65

This example applies `nma_security_matrix` to the concrete FIPS 204 parameters and primitives
through ordinary imports.
-/

public section

open OracleComp OracleSpec ENNReal
open LatticeCrypto

namespace MLDSA.SecurityMatrixNMATest

open Concrete

local notation "prims" => concretePrimitives mldsa65

noncomputable local instance : DecidableEq (concretePrimitives mldsa65).High :=
  inferInstanceAs (DecidableEq Rq)

noncomputable local instance : Inhabited (Commitment mldsa65 prims) :=
  ⟨Vector.replicate _ (0 : Rq)⟩

noncomputable local instance : Inhabited (Response mldsa65 prims) :=
  ⟨(0, Vector.replicate _ (Vector.replicate _ false))⟩

/-- Every EUF-NMA adversary of the explicit-matrix ML-DSA-65 signature is bounded by the
uniform-matrix MLWE and SelfTargetMSIS advantages of the reductions run on its ROM forger. -/
theorem mldsa65_nma_security_matrix {M : Type} [DecidableEq M] {maxAttempts : ℕ}
    (adv : SignatureAlg.EufNmaAdversary
      (matrixSignature mldsa65 prims concreteNTTRingOps M maxAttempts)) :
    SignatureAlg.eufNmaAdvantage (FiatShamirWithAbort.runtime M) adv ≤
      LearningWithErrors.advantage (NMA.mldsaMatrixMLWE mldsa65 concreteNTTRingOps)
        (NMA.distinguisherBRom mldsa65 prims concreteNTTRingOps
          (romMainOfMatrix mldsa65 prims concreteNTTRingOps adv)) +
      SelfTargetMSIS.advantage (NMA.extractorCRom mldsa65 prims concreteNTTRingOps
        (romMainOfMatrix mldsa65 prims concreteNTTRingOps adv)) :=
  nma_security_matrix mldsa65 prims concreteNTTRingOps adv

end MLDSA.SecurityMatrixNMATest
