/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import LatticeCrypto.MLDSA.SecurityExpandARO

/-!
# Full-key forgers in the ML-DSA ExpandA random-oracle game

The ROM bound applies through an ordinary import to a forger that uses the low half of the
public key to choose its commitment.
-/

public section

open OracleComp LatticeCrypto

namespace MLDSA.ExpandAROTest

open NMA

variable (p : Params) (prims : Primitives p) (nttOps : NTTRingOps)
  [DecidableEq prims.High] [NeZero p.gamma1]

/-- The bound applies to a forger that computes its commitment from `t₀`. -/
theorem romNmaAdvantage_lowBitsForger_le
    [Inhabited (Commitment p prims)] [Inhabited (Response p prims)] :
    let main : FullPublicKey p prims →
        OracleComp (RomSpec p prims Unit) (Unit × Option (Commitment p prims × Response p prims)) :=
      fun fpk => pure ((), some (prims.highBitsVec fpk.t0, default))
    romNmaAdvantage p prims nttOps main ≤
      LearningWithErrors.advantage (mldsaMatrixMLWE p nttOps)
        (distinguisherBRom p prims nttOps main) +
      SelfTargetMSIS.advantage (extractorCRom p prims nttOps main) :=
  nma_security_rom p prims nttOps _

end MLDSA.ExpandAROTest
