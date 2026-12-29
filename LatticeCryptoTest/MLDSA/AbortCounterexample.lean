/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import LatticeCrypto.MLDSA.SecurityMatrix

/-!
# Primitive laws compatible with certain abort

The algebraic laws used for explicit-matrix ML-DSA place no constraint on the hint weight.
Change that field to return `ω + 1`. Every lawful bundle gives another lawful bundle,
and a signing attempt with the latter aborts with probability one on every key.
This example concerns the abstract interface. FIPS 204 counts the set bits in the hint.
-/

public section

open OracleComp OracleSpec
open LatticeCrypto

namespace MLDSA.AbortCounterexample

variable (p : Params) (prims : Primitives p) (nttOps : NTTRingOps)

/-- A primitive bundle whose reported hint weight always exceeds the threshold. -/
abbrev overweight := { prims with hintWeight := fun _ => p.omega + 1 }

/-- All primitive laws survive the change of hint weight. -/
theorem overweight_laws (laws : prims.Laws nttOps) : (overweight p prims).Laws nttOps :=
  { laws with }

/-- Every key aborts on every honest attempt with this primitive bundle. -/
theorem prEvent_overweight_abort [DecidableEq prims.High] [NeZero p.gamma1]
    (pk : MatrixPublicKey p (overweight p prims)) (sk : SecretKey p) :
    Pr{let x ← (identificationSchemeMatrix p (overweight p prims) nttOps).honestExecution pk sk}[
      x = none] = 1 := by
  have hr (st : SigningState p) (c : CommitHashBytes p) :
      (identificationSchemeMatrix p (overweight p prims) nttOps).respond pk sk st c =
        pure none := by
    change (identificationScheme p (overweight p prims) nttOps).respond pk.fpk.pk sk st c = _
    simp [identificationScheme, overweight]
  simp [IdenSchemeWithAbort.honestExecution, hr]

end MLDSA.AbortCounterexample
