/-
Copyright (c) 2026 Nicolas Consigny. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Consigny
-/

module

public import HashSig.SLHDSA.Concrete.ShakeLanes
public import HashSig.SLHDSA.Concrete.Sha2Seed

/-!
# The internal algorithms at the approved parameter sets

`approvedAlgorithms set` is FIPS 205 Algorithms 18 to 20 at an approved parameter set, over
`approvedPrimitives set`. It compiles to `laneAlgorithms` for SHAKE and `seedAlgorithms` for SHA2.

`approvedAlgorithms_eq_approvedAlgorithmsLanes` states that the two are equal, at every set and on
every input. A reader who wants to know what the algorithms compute reads `approvedAlgorithms`: the
lanes occur in the compiled code and in the proof only.
-/

public section

namespace SLHDSA.Concrete

/-- The internal algorithms at an approved parameter set. -/
@[expose] def approvedAlgorithms (set : FipsParameterSet) :
    GeneralScheme.InternalAlgorithms set.validatedParams (approvedPrimitives set) :=
  GeneralScheme.internalAlgorithms set.validatedParams (approvedPrimitives set)

/-- `approvedAlgorithms`, with SHAKE lane nodes and prepared SHA2 public seeds. -/
def approvedAlgorithmsLanes : (set : FipsParameterSet) →
    GeneralScheme.InternalAlgorithms set.validatedParams (approvedPrimitives set)
  | .SLHDSA_SHAKE_128s | .SLHDSA_SHAKE_128f | .SLHDSA_SHAKE_192s | .SLHDSA_SHAKE_192f
  | .SLHDSA_SHAKE_256s | .SLHDSA_SHAKE_256f => laneAlgorithms _ (by decide)
  | .SLHDSA_SHA2_128s | .SLHDSA_SHA2_128f | .SLHDSA_SHA2_192s | .SLHDSA_SHA2_192f
  | .SLHDSA_SHA2_256s | .SLHDSA_SHA2_256f => seedAlgorithms _ (by decide)

/-- Calls of `approvedAlgorithms` compile as calls of `approvedAlgorithmsLanes`. -/
@[csimp] theorem approvedAlgorithms_eq_approvedAlgorithmsLanes :
    @approvedAlgorithms = @approvedAlgorithmsLanes := by
  funext set
  cases set with
  | SLHDSA_SHAKE_128s | SLHDSA_SHAKE_128f | SLHDSA_SHAKE_192s | SLHDSA_SHAKE_192f
  | SLHDSA_SHAKE_256s | SLHDSA_SHAKE_256f => exact (laneAlgorithms_eq _ _).symm
  | _ => exact (seedAlgorithms_eq _ _).symm

end SLHDSA.Concrete
