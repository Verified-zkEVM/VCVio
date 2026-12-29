/-
Copyright (c) 2026 Nicolas Consigny. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Consigny
-/

module

public import HashSig.SLHDSA.Concrete.ShakeLanes

/-!
# Internal SLH-DSA algorithms for the approved parameter sets

`SLHDSA.Concrete.approvedAlgorithms` selects FIPS 205 Algorithms 18–20 for a named
parameter set. The internal signing and verification functions take a framed message.
The external interface applies the framing for pure or prehash mode.

## Main statements

`SLHDSA.Concrete.approvedAlgorithms_eq_approvedAlgorithmsLanes` proves that the
lane implementation agrees with the specification on every input at all twelve
parameter sets. Lean uses this equality when it compiles calls to `approvedAlgorithms`.

## Implementation notes

The SHAKE implementation stores nodes in Keccak lanes.
The SHA-2 sets use the byte-vector algorithms.
-/

public section

namespace SLHDSA.Concrete

/-- Key generation, signing and verification with the primitives of the selected parameter set. -/
@[expose] def approvedAlgorithms (set : FipsParameterSet) :
    GeneralScheme.InternalAlgorithms set.validatedParams (approvedPrimitives set) :=
  GeneralScheme.internalAlgorithms set.validatedParams (approvedPrimitives set)

/-- Use Keccak lanes for SHAKE nodes and byte vectors for SHA-2 nodes. -/
def approvedAlgorithmsLanes : (set : FipsParameterSet) →
    GeneralScheme.InternalAlgorithms set.validatedParams (approvedPrimitives set)
  | .SLHDSA_SHAKE_128s | .SLHDSA_SHAKE_128f | .SLHDSA_SHAKE_192s | .SLHDSA_SHAKE_192f
  | .SLHDSA_SHAKE_256s | .SLHDSA_SHAKE_256f => laneAlgorithms _ (by decide)
  | set => GeneralScheme.internalAlgorithms set.validatedParams (approvedPrimitives set)

/-- Calls of `approvedAlgorithms` compile as calls of `approvedAlgorithmsLanes`. -/
@[csimp] theorem approvedAlgorithms_eq_approvedAlgorithmsLanes :
    @approvedAlgorithms = @approvedAlgorithmsLanes := by
  funext set
  cases set with
  | SLHDSA_SHAKE_128s | SLHDSA_SHAKE_128f | SLHDSA_SHAKE_192s | SLHDSA_SHAKE_192f
  | SLHDSA_SHAKE_256s | SLHDSA_SHAKE_256f => exact (laneAlgorithms_eq _ _).symm
  | _ => rfl

end SLHDSA.Concrete
