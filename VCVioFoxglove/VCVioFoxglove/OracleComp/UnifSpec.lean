/-
Copyright (c) 2026 Julian Sutherland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/

module

public import VCVioFoxglove.OracleComp.Interp
public import Foxglove.Example

/-! # Uniform selection

The query of `unifSpec` interprets to Foxglove's rejection sampler `Interp.split`, so it is
uniform (`wp_split`). -/

@[expose] public section

namespace Foxglove

open Interp

/-- **Uniform sampling.**  The query `unifSpec.query n` reports a value uniformly distributed
on `Fin (n + 1)`: it interprets to `split n` (`wp_split`). -/
theorem wp_unifSpec_query (n : ℕ) :
    ⊢ wp (unifSpec.query n : OracleComp unifSpec (Fin (n + 1)))
        ⦃X, X ~ PMF.unifFintype (Fin (n + 1))⦄ := by
  have hq : BernoulliInterpretable.interp (unifSpec.query n : OracleComp unifSpec (Fin (n + 1)))
      = split n := by
    change (split n >>= fun x ↦ pure x) = split n
    exact bind_pure _
  change ⊢ wp (BernoulliInterpretable.interp
    (unifSpec.query n : OracleComp unifSpec (Fin (n + 1))))
      ⦃X, X ~ PMF.unifFintype (Fin (n + 1))⦄
  rw [hq]
  exact wp_split n

end Foxglove
