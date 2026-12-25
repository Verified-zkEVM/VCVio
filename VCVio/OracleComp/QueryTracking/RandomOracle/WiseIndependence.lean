/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.OracleComp.QueryTracking.RandomOracle.Observation
import VCVio.EvalDist.IndepProduct
import VCVio.OracleComp.Constructions.SampleableType.Measure
import VCVio.OracleComp.EvalDist.Sum

/-!
# `q`-wise independent random functions

A random function `D → R` is `q`-wise independent when its values at any at most `q` distinct inputs
are independent and uniform (`IsWiseIndependent`). The domain may be infinite. On a finite domain
this is agreement with a uniform table on restrictions of size `q`
(`agreeOnRestrictions_uniformSample_iff`), so an adaptive program that reads at most `q` distinct
inputs cannot tell the function from a uniform one.

`PRFScheme.isWiseIndependent_iff_prfAdvantage_eq_zero` states the consequence for pseudorandom
functions on any domain.

## References

* Itay Berman, Iftach Haitner, Ilan Komargodski and Moni Naor, *Hardness-Preserving Reductions via
  Cuckoo Hashing*, [arXiv:2105.01409](https://arxiv.org/abs/2105.01409), Definition 2.5. They ask
  for exactly `k` distinct inputs. Asking for at most `q` also covers domains with fewer than `q`
  elements.
-/

public section

open scoped ENNReal

namespace OracleComp

variable {D E R : Type}

/-- The values of the random function `μ` at any at most `q` distinct inputs are independent and
uniform on the finite type `R`. -/
@[expose] def IsWiseIndependent (q : ℕ) (μ : ProbComp (D → R)) : Prop :=
  ∀ s : Finset D, s.card ≤ q → ∀ y : D → R,
    Pr{let f ← μ}[∀ i ∈ s, f i = y i] = (Nat.card R : ℝ≥0∞)⁻¹ ^ s.card

namespace IsWiseIndependent

variable {q n : ℕ} {μ : ProbComp (D → R)}

/-- `q`-wise independence gives `n`-wise independence for `n ≤ q`. -/
theorem mono (h : IsWiseIndependent q μ) (hn : n ≤ q) : IsWiseIndependent n μ :=
  fun s hs => h s (hs.trans hn)

/-- Renaming the inputs along an injective map preserves `q`-wise independence. -/
theorem comp (h : IsWiseIndependent q μ) {f : E → D} (hf : f.Injective) :
    IsWiseIndependent q ((· ∘ f) <$> μ) := by
  intro s hs y
  obtain ⟨base, -⟩ := support_nonempty μ
  have := h (s.map ⟨f, hf⟩) (by simpa using hs) (Function.extend f y base)
  simpa [prEvent_map, hf.extend_apply] using this

end IsWiseIndependent

variable [Finite D] [SampleableType R] [SampleableType (D → R)]

/-- A uniform function on a finite domain is `q`-wise independent for every `q`. -/
theorem isWiseIndependent_uniformSample (q : ℕ) : IsWiseIndependent q ($ᵗ (D → R)) := by
  classical
  intro s _ y
  let := Fintype.ofFinite D
  have := SampleableType.finite R
  have huniform : ($ᵗ (D → R) : ProbComp _) =ᵈ Fintype.mPi fun _ => ($ᵗ R : ProbComp R) :=
    evalDistEq_of_forall_prEvent_eq_output fun z => by
      rw [prEvent_eq_mPi]
      simp [SampleableType.prEvent_uniformSample_eq_singleton_natCard, Nat.card_fun,
        ENNReal.inv_pow]
  rw [huniform.prEvent_eq, prEvent_forall_coord_mPi _ fun i r => i ∈ s → r = y i,
    ← Finset.prod_subset s.subset_univ fun i _ hi => by simp [hi]]
  exact Finset.prod_eq_pow_card fun i hi => by
    simp [hi, SampleableType.prEvent_uniformSample_eq_singleton_natCard]

/-- On a finite domain, `q`-wise independence is agreement with a uniform table on every restriction
to at most `q` inputs. -/
theorem agreeOnRestrictions_uniformSample_iff {q : ℕ} {μ : ProbComp (D → R)} :
    AgreeOnRestrictions (R := fun _ : D => R) q μ ($ᵗ (D → R)) ↔ IsWiseIndependent q μ := by
  rw [agreeOnRestrictions_iff_prEvent]
  exact forall₃_congr fun s hs y => by rw [isWiseIndependent_uniformSample q s hs y]

end OracleComp
