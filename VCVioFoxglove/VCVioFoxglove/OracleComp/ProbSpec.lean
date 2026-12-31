/-
Copyright (c) 2026 Julian Sutherland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/

module

public import VCVioFoxglove.OracleComp.Interp
public import Foxglove.Interp.Bernoulli.SamplingRules

/-! # Uniform selection with an unused index

The query of `probSpec` at `(n, m)` interprets to Foxglove's rejection sampler `Interp.split m`,
so it is uniform on `Fin (m + 1)` (`wp_split`).  The first component `n` plays no part. -/

public section

namespace Foxglove

open Interp

/-- The query `probSpec.query (n, m)` interprets to `split m`. -/
lemma interp_probSpec_query (n m : ℕ) :
    BernoulliInterpretable.interp (probSpec.query (n, m) : OracleComp probSpec (Fin (m + 1)))
      = split m := by
  change (split m >>= fun x ↦ pure x) = split m
  exact bind_pure _

/-- **Uniform sampling.**  The query `probSpec.query (n, m)` reports a value uniformly
distributed on `Fin (m + 1)`: it interprets to `split m` (`wp_split`). -/
theorem wp_probSpec_query (n m : ℕ) :
    ⊢ wp (probSpec.query (n, m) : OracleComp probSpec (Fin (m + 1)))
        ⦃X, X ~ PMF.unifFintype (Fin (m + 1))⦄ := by
  rw [← Proofs.wp_interp, interp_probSpec_query]
  exact wp_split m

end Foxglove
