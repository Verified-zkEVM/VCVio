/-
Copyright (c) 2026 Nicolas Consigny. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Consigny
-/

module

public import HashSig.SLHDSA.Concrete.ShakeLanes

/-!
# The internal algorithms at the approved parameter sets

`approvedAlgorithms set` is FIPS 205 Algorithms 18 to 20 at an approved parameter set, over
`approvedPrimitives set`. At the SHAKE sets it compiles to `laneAlgorithms`.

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

/-- `approvedAlgorithms`, on nodes of lanes at the SHAKE sets. -/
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
