/-
Copyright (c) 2026 Julian Sutherland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/

module

public import VCVioFoxglove.OracleComp.CoinSpec

/-! # Regression: the fair-coin interpretation is opt-in

`coinSpec` unfolds to `Unit →ₒ Bool`, so its interpretation by a fair flip also applies to any
specification of that shape.  Without `open scoped Foxglove.CoinSpec` no such specification is
interpretable.  With it, `coinSpec` is, and so is a bare `Unit →ₒ Bool`. -/

public section

namespace Foxglove.Test

open Interp OracleSpec

/-- Outside the scope, a specification `Unit →ₒ Bool` has no interpretation by coin flips. -/
example : True := by
  fail_if_success
    have : OracleBernoulliInterpretable (Unit →ₒ Bool) := inferInstance
  trivial

/-- Outside the scope, neither has `coinSpec`. -/
example : True := by
  fail_if_success
    have : OracleBernoulliInterpretable coinSpec := inferInstance
  trivial

section Scoped

open scoped Foxglove.CoinSpec

/-- Inside the scope, programs over `coinSpec` are Foxglove programs. -/
example : BernoulliInterpretable (OracleComp coinSpec) := inferInstance

/-- Inside the scope, the instance also applies to a bare `Unit →ₒ Bool`.  This is why it is
scoped. -/
example : OracleBernoulliInterpretable (Unit →ₒ Bool) := inferInstance

end Scoped

end Foxglove.Test
