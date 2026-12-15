/-
Copyright (c) 2026 zkSecurity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kobi Gurkan, Quang Dao
-/

module
public import VCVio.CryptoFoundations.GroupModel.LinearFunctional.Affine
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import VCVio.EvalDist.ProbabilityBounds

/-! # Extraction and independent affine collision bounds

The extraction split applies to adaptive representations. The collision bound requires a fresh
scalar independent of the coefficients.
-/

public section

open OracleComp

namespace GroupModel.LinearFunctional

/-- A fresh uniform scalar satisfies a nonconstant affine equation with probability at most
one over the field size, even when the coefficients depend on an earlier computation. -/
theorem prEvent_affine_uniform_le {F γ : Type} [Field F] [Fintype F] [SampleableType F]
    (oa : ProbComp γ) (a b t : γ → F) (ha : ∀ z ∈ support oa, a z ≠ 0) :
    Pr{let z ← oa; let ρ ← $ᵗ F}[a z * ρ + b z = t z] ≤ 1 / Fintype.card F := by
  refine prEvent_bind_le_of_support fun z hz => ?_
  have hi : Function.Injective (fun ρ : F => a z * ρ + b z) :=
    fun _ _ h => mul_left_cancel₀ (ha z hz) (add_right_cancel h)
  simpa only [Nat.card_eq_fintype_card, one_div] using
    SampleableType.prEvent_uniformSample_apply_eq_le hi (t z)

end GroupModel.LinearFunctional
