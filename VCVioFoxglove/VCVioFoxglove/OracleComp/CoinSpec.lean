/-
Copyright (c) 2026 Julian Sutherland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/

module

public import VCVioFoxglove.OracleComp.ROMRules

/-! # The fair coin

The query of `coinSpec` interprets to one fair coin flip, `Interp.flip half`, so it is uniform on
`Bool` (`WP_FLIP`).

The interpretation is the instance `CoinSpec.instOracleBernoulliInterpretable`, which is scoped:
write `open scoped Foxglove.CoinSpec` to use `wp` on programs over `coinSpec`.  It is not a
global instance because `coinSpec` is a reducible abbreviation of `Unit →ₒ Bool`.  Instance
search unfolds it, so the instance also answers the queries of any other specification of that
shape.  A random oracle `Unit →ₒ Bool` would then be given a fresh coin at every query, where
its handler returns the cached answer to a repeated one. -/

public section

namespace Foxglove

open Interp

namespace CoinSpec

/-- `coinSpec.query ()` is answered by one fair coin flip.  The instance is scoped, since it
applies to every specification that unfolds to `Unit →ₒ Bool`. -/
scoped instance instOracleBernoulliInterpretable : OracleBernoulliInterpretable coinSpec where
  interp_op _ := Interp.flip half

end CoinSpec

open scoped CoinSpec

/-- The query `coinSpec.query ()` interprets to a fair flip. -/
lemma interp_coinSpec_query :
    BernoulliInterpretable.interp (coinSpec.query () : OracleComp coinSpec Bool)
      = Interp.flip half := by
  change (Interp.flip half >>= fun x ↦ pure x) = Interp.flip half
  exact bind_pure _

/-- **Fair coin.**  The query `coinSpec.query ()` reports a uniformly distributed `Bool`: it
interprets to a fair flip (`WP_FLIP`). -/
theorem wp_coinSpec_query :
    ⊢ wp (coinSpec.query () : OracleComp coinSpec Bool)
        ⦃X, X ~ PMF.unifFintype Bool⦄ := by
  rw [← Proofs.wp_interp, interp_coinSpec_query, ← bernoulliWeights_half]
  exact WP_FLIP

end Foxglove
