/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import LatticeCrypto.MLDSA.SecurityMatrix
public import Extern.MLDSA.Laws

/-!
# Explicit-matrix identification at ML-DSA-65

These examples apply perfect HVZK and both probability bounds to the concrete FIPS 204
parameters and primitives through ordinary imports.
-/

public section

open OracleComp OracleSpec ENNReal
open LatticeCrypto

namespace MLDSA.SecurityMatrixTest

open Concrete

local notation "prims" => concretePrimitives mldsa65

noncomputable local instance : DecidableEq (concretePrimitives mldsa65).High :=
  inferInstanceAs (DecidableEq Rq)

private theorem laws : Primitives.Laws prims concreteNTTRingOps :=
  concretePrimitives_laws _ (Or.inr (Or.inl rfl))

/-- The explicit-matrix ML-DSA-65 simulator achieves perfect HVZK. -/
theorem mldsa65_perfectHVZK :
    (identificationSchemeMatrix mldsa65 prims concreteNTTRingOps).PerfectHVZK
      (simMatrix mldsa65 prims concreteNTTRingOps) :=
  identificationSchemeMatrix_perfectHVZK _ _ _ laws (by decide)

/-- Each commitment on a good ML-DSA-65 key has probability at most `2⁻²⁵⁶`. -/
theorem mldsa65_commit_le (pk : MatrixPublicKey mldsa65 prims) (sk : SecretKey mldsa65)
    (hu : pk.HasUnitEntry concreteNTTRingOps) (cm : Commitment mldsa65 prims) :
    Pr{let x ← Prod.fst <$> (identificationSchemeMatrix mldsa65 prims concreteNTTRingOps).commit
        pk sk}[x = cm] ≤ ENNReal.ofReal ((2 : ℝ) ^ 256)⁻¹ :=
  (prEvent_commitMatrix_eq_le_ofReal _ _ _ laws (by decide) pk sk hu cm).trans
    (ENNReal.ofReal_le_ofReal commitGuessing_mldsa65_lt.le)

/-- Uniform-matrix ML-DSA-65 key generation produces a bad key with probability at most `2⁻⁴⁴⁹`. -/
theorem mldsa65_bad_key_le :
    Pr{let ks ← (matrixRelation mldsa65 prims concreteNTTRingOps).gen}[
      ¬ ks.1.HasUnitEntry concreteNTTRingOps] ≤
      ENNReal.ofReal ((2 : ℝ) ^ 449)⁻¹ :=
  (prEvent_matrixRelation_not_hasUnitEntry_le_ofReal mldsa65 prims).trans
    (ENNReal.ofReal_le_ofReal noUnitEntry_mldsa65_lt.le)

end MLDSA.SecurityMatrixTest
