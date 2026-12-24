/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/

module

public import VCVio.EvalDist.EvalDistEq
public import VCVio.EvalDist.MeasureTVDist.Basic
public import VCVio.EvalDist.MeasureTVDist.Bind
public import VCVio.EvalDist.ProbabilityNotation

/-!
# Total variation under the discrete σ-algebra

`measureTVDist` compares the successful-output measures of two computations and needs a
`MeasurableSpace` on the output type. `discreteTVDist mx my : ℝ` is the same total variation
distance with the discrete σ-algebra `⊤`, selected locally by `letI : MeasurableSpace α := ⊤`.
Statements about it carry no measurable-space hypothesis: every set of outputs is an event, and
every continuation is measurable.

Failure mass is counted. Output measures may have total mass below one, and on such measures the
distance equals the total variation after adding the missing mass as an explicit failure outcome
(see `ToMathlib.MeasureTheory.Measure.TotalVariation`): a computation that always fails is at
distance one from a computation that never fails.

An event's probability under one computation is at most its probability under another plus the
discrete total-variation distance between them: `μ(E) ≤ ν(E) + d_TV(μ, ν)`.

## Main definitions

* `discreteTVDist mx my`: the real total variation distance of the output measures, with every
  set of outputs measurable.

## Main statements

* `discreteTVDist.eq_measureTVDist`: on a type whose measurable space is discrete,
  `discreteTVDist` equals `measureTVDist`.
* `ofReal_discreteTVDist_eq`: `ENNReal.ofReal (discreteTVDist mx my)` is `measureETVDist mx my`
  for the discrete σ-algebra.
* `discreteTVDist.bind_le`, `discreteTVDist.map_le`: running the same continuation or function on
  both computations does not increase the distance.
* `prEvent_le_prEvent_add_ofReal_discreteTVDist`: every event is at most as likely under `mx` as
  under `my` plus the distance.
* `prEvent_le_of_discreteTVDist_le`, `one_sub_le_prEvent_of_discreteTVDist_le`: transfer an upper
  bound, or a lower bound of the form `1 - ε`, on an event's probability from one computation to
  the other.

## References

* A. Chiesa, E. Yogev, *Building Cryptographic Proofs from Hash Functions*, Definition 1.2.9
  (statistical distance).
-/

public section

open MeasureTheory
open scoped ENNReal

universe u v

variable {m : Type u → Type v} {α β : Type u}

/-- The total variation distance between `mx` and `my`, in `ℝ`, with every set of outputs
measurable: `measureTVDist mx my` for the discrete σ-algebra `⊤` on `α`. For finitely supported
outputs this is the statistical distance. Use it when the output type has no `MeasurableSpace`
instance, or to avoid measurability side conditions. -/
@[expose] noncomputable def discreteTVDist [EvalDistSemantics m] (mx my : m α) : ℝ :=
  letI : MeasurableSpace α := ⊤
  measureTVDist mx my

namespace discreteTVDist

variable [EvalDistSemantics m]

/-- When the measurable space on `α` is discrete, `discreteTVDist` equals `measureTVDist`. -/
theorem eq_measureTVDist [MeasurableSpace α] [DiscreteMeasurableSpace α] (mx my : m α) :
    discreteTVDist mx my = measureTVDist mx my := by
  have h : ‹MeasurableSpace α› = ⊤ := top_unique fun _ _ => MeasurableSet.of_discrete
  cases h
  rfl

@[simp]
theorem self (mx : m α) : discreteTVDist mx mx = 0 := by
  let : MeasurableSpace α := ⊤
  exact measureTVDist_self mx

theorem comm (mx my : m α) : discreteTVDist mx my = discreteTVDist my mx := by
  let : MeasurableSpace α := ⊤
  exact measureTVDist_comm mx my

theorem nonneg (mx my : m α) : 0 ≤ discreteTVDist mx my := by
  let : MeasurableSpace α := ⊤
  exact measureTVDist_nonneg mx my

theorem triangle (mx my mz : m α) :
    discreteTVDist mx mz ≤ discreteTVDist mx my + discreteTVDist my mz := by
  let : MeasurableSpace α := ⊤
  exact measureTVDist_triangle mx my mz

theorem le_one (mx my : m α) : discreteTVDist mx my ≤ 1 := by
  let : MeasurableSpace α := ⊤
  exact measureTVDist_le_one mx my

/-- A common continuation contracts the distance. -/
theorem bind_le [Monad m] [LawfulEvalDistSemantics m] (mx my : m α) (f : α → m β) :
    discreteTVDist (mx >>= f) (my >>= f) ≤ discreteTVDist mx my := by
  let : MeasurableSpace α := ⊤
  let : MeasurableSpace β := ⊤
  exact measureTVDist_bind_le mx my f (fun _ _ => trivial)

/-- A common map contracts the distance. -/
theorem map_le [Monad m] [LawfulMonad m] [LawfulEvalDistSemantics m]
    (mx my : m α) (f : α → β) :
    discreteTVDist (f <$> mx) (f <$> my) ≤ discreteTVDist mx my := by
  simpa only [map_eq_bind_pure_comp] using bind_le mx my (pure ∘ f)

/-- Two `pure` computations returning distinct values are at distance one. -/
theorem pure_pure_of_ne [Monad m] [LawfulPureEvalDistSemantics m] {a b : α} (h : a ≠ b) :
    discreteTVDist (pure a : m α) (pure b) = 1 := by
  let : MeasurableSpace α := ⊤
  exact measureTVDist_pure_pure_of_ne h

/-- Two `pure` computations are at distance zero when they return the same value and at distance
one otherwise. -/
theorem pure_pure [Monad m] [LawfulPureEvalDistSemantics m] (a b : α) [Decidable (a = b)] :
    discreteTVDist (pure a : m α) (pure b) = if a = b then 0 else 1 := by
  let : MeasurableSpace α := ⊤
  exact measureTVDist_pure_pure a b

end discreteTVDist

section eventTransfer

open scoped NNReal

variable {m : Type → Type v} [EvalDistSemantics m] {β : Type}

/-- `ENNReal.ofReal (discreteTVDist p q)` is the distance `measureETVDist p q` in `ℝ≥0∞`, for the
discrete σ-algebra on `β`. -/
theorem ofReal_discreteTVDist_eq (p q : m β) :
    ENNReal.ofReal (discreteTVDist p q) = (letI : MeasurableSpace β := ⊤; measureETVDist p q) := by
  let : MeasurableSpace β := ⊤
  unfold discreteTVDist measureTVDist
  exact ENNReal.ofReal_toReal (Measure.statEDist_ne_top _ _
    (EvalDistSemantics.apply_univ_le_one _) (EvalDistSemantics.apply_univ_le_one _))

variable [Monad m] [LawfulMonad m] [LawfulEvalDistSemantics m]

/-- Computations equal in distribution are at distance zero. -/
theorem discreteTVDist.eq_zero_of_evalDistEq {mx my : m β} (h : mx =ᵈ my) :
    discreteTVDist mx my = 0 := by
  let : MeasurableSpace β := ⊤
  unfold discreteTVDist measureTVDist
  rw [h.evalDist_eq]
  exact Measure.statDist_self _

/-- **Probability transfer across total variation.** For any event `p`, its probability under
`mx` is at most its probability under `my` plus `discreteTVDist mx my`. -/
theorem prEvent_le_prEvent_add_ofReal_discreteTVDist (mx my : m β)
    (p : β → Prop) :
    Pr{let x ← mx}[p x] ≤ Pr{let x ← my}[p x] + ENNReal.ofReal (discreteTVDist mx my) := by
  let : MeasurableSpace β := ⊤
  rw [prEvent_eq_evalDist mx p measurable_from_top, prEvent_eq_evalDist my p measurable_from_top,
    discreteTVDist, measureTVDist, Measure.statDist, ENNReal.ofReal_toReal
      (Measure.statEDist_ne_top _ _ (EvalDistSemantics.apply_univ_le_one _)
        (EvalDistSemantics.apply_univ_le_one _))]
  calc 𝒟[mx] {x | p x} ≤ 𝒟[my] {x | p x} + (𝒟[mx] {x | p x} - 𝒟[my] {x | p x}) := le_add_tsub
    _ ≤ _ := by
      gcongr; exact le_self_add.trans (measure_absDiff_apply_le_measureETVDist mx my trivial)

/-- If `discreteTVDist mx my ≤ d` and an event has probability at most `ε` under `my`, then it has
probability at most `ε + d` under `mx`. -/
theorem prEvent_le_of_discreteTVDist_le (mx my : m β) (p : β → Prop)
    {d : ℝ} {ε : ℝ≥0∞} (hTV : discreteTVDist mx my ≤ d)
    (hEvent : Pr{let x ← my}[p x] ≤ ε) :
    Pr{let x ← mx}[p x] ≤ ε + ENNReal.ofReal d :=
  (prEvent_le_prEvent_add_ofReal_discreteTVDist mx my p).trans
    (add_le_add hEvent (ENNReal.ofReal_le_ofReal hTV))

/-- If `discreteTVDist mx my ≤ δ` and an event has probability at least `1 - ε` under `mx`, then
it has probability at least `1 - (ε + δ)` under `my`. This transfers a completeness bound. The
subtraction is truncated subtraction in `ℝ≥0∞`, and the statement also holds when
`ε + δ > 1`. -/
theorem one_sub_le_prEvent_of_discreteTVDist_le (mx my : m β) (p : β → Prop)
    {ε δ : ℝ≥0} (hTV : discreteTVDist mx my ≤ (δ : ℝ))
    (hEvent : 1 - (ε : ℝ≥0∞) ≤ Pr{let x ← mx}[p x]) :
    1 - ((ε + δ : ℝ≥0) : ℝ≥0∞) ≤ Pr{let x ← my}[p x] := by
  have h := hEvent.trans ((prEvent_le_prEvent_add_ofReal_discreteTVDist mx my p).trans
    (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hTV)))
  rw [ENNReal.ofReal_coe_nnreal] at h
  rw [ENNReal.coe_add, ← tsub_tsub]
  exact tsub_le_iff_right.mpr h

end eventTransfer
