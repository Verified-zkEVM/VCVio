/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
public import PolyFun.Control.Monad.Measure.EvalDistEq
public import VCVio.EvalDist.Defs.Measure.Core
public import VCVio.EvalDist.ProbabilityNotation
public import VCVio.EvalDist.Monad.Support
public import ToMathlib.MeasureTheory.Measure.IndependentDraws
public import ToMathlib.MeasureTheory.Measure.Bounds
import ToCslib.Probability.UniformOn

/-!
# Measure laws for bind

This file proves laws about `𝒟[mx]` (`evalDist mx`), the measure of successful outputs of a
computation `mx : m α`, for an arbitrary monad `m` with `EvalDistSemantics m` and
`LawfulEvalDistSemantics m`. Both classes are defined in PolyFun's
`PolyFun.Control.Monad.Measure`. The lawful class says that `pure x` denotes the Dirac measure
at `x` and that `mx >>= f` denotes the Giry bind of `𝒟[mx]` and `fun x => 𝒟[f x]` when that
family of measures is measurable. `𝒟[mx]` is a subprobability measure, and the mass it is missing
is the probability that `mx` fails or does not terminate. A computation is lossless when its
measure has total mass one.

The laws cover exchanging two computations that do not read each other's results, reindexing a
uniform draw by a bijection, comparing two continuations after a common first computation, and
bounding an expectation or an event by the possible outputs. The general exchange law needs the
continuation's measure to be jointly measurable in both results. The three-draw law
`evalDist_bind_bind_bind_rotate` assumes discrete intermediate result types and allows any
final result type. Inside an event, `prEvent_bind_bind_swap_of_countable_left` exchanges a
computation with a countable result type with any other computation. A bound on an
`ENNReal`-valued observation at every possible output bounds its expectation, and an
observation that is at least `1` on an event bounds the event's probability (Markov's
inequality).

Only `le_evalDist_bind_apply` assumes a lossless computation, and only the reindexing laws
assume a uniform one. No law requires a continuation to be lossless.

## Main statements

* `evalDist_bind_bind_swap`: two computations that do not read each other's results can run in
  either order, when the continuation's measure is jointly measurable in both results.
* `evalDist_bind_bind_swap_of_countable`: the same exchange for countable result types, where
  joint measurability is automatic.
* `evalDist_bind_bijective_of_uniform`: composing a uniform draw with a bijection before the
  continuation does not change the measure.
* `evalDist_bind_apply_le_add_of_bad`: an event after `mx >>= f` has probability at most the
  mass of a bad set of intermediate results plus a bound that holds outside it.
* `evalDist_bind_apply_le_add_of_disagree`: if, outside a bad set, an event is at most `ε` more
  likely after `f` than after `g`, then after `mx >>= f` it is at most the bad mass plus `ε` more
  likely than after `mx >>= g`.
* `evalDist.ae_of_forall_mem_support`: a measurable property of every possible output holds
  almost everywhere under `𝒟[mx]`.
* `EvalDistEq.bind_congr_of_support`: continuations that are equal in distribution at every possible
  output of `mx` give binds that are equal in distribution. In
  `EvalDistEq.bind_of_map_of_support` the first computations differ too, and have the same
  distribution after a map.
* `prEvent_le_lintegral_id_evalDist_map`: Markov's inequality for an `ENNReal`-valued
  observation.
-/

public section

open MeasureTheory ProbabilityTheory Function

universe u v w

variable {m : Type u → Type v} [Monad m] [EvalDistSemantics m]
  [LawfulEvalDistSemantics m] {α β γ δ : Type u}
  [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]

/-- If `𝒟[mx]` is uniform on `α`, applying a bijection `e : α → α` to the drawn value before the
continuation `f` does not change the measure: `mx >>= f ∘ e` and `mx >>= f` have the same
measure. `evalDist_bind_uniform_equiv` in `VCVio/EvalDist/Monad/UniformTable.lean` states the
same law for an equivalence on a finite type. -/
theorem evalDist_bind_bijective_of_uniform [LawfulMonad m]
    [DiscreteMeasurableSpace α] [MeasurableSingletonClass α]
    (mx : m α) (huniform : 𝒟[mx] = uniformOn Set.univ)
    (e : α → α) (he : Function.Bijective e) (f : α → m β) :
    𝒟[mx >>= fun x => f (e x)] = 𝒟[mx >>= f] := by
  have hmap : 𝒟[e <$> mx] = 𝒟[mx] := by
    rw [evalDist_map_of_discrete, huniform]
    exact map_uniformOn_univ_of_bijective Measurable.of_discrete he
  have hprogram : (mx >>= fun x => f (e x)) = (e <$> mx) >>= f := by
    simp [map_eq_bind_pure_comp, bind_assoc]
  rw [hprogram, evalDist_bind_of_discrete, hmap]
  exact (evalDist_bind_of_discrete mx f).symm

/-- A bijection transports a uniform draw to a possibly different uniformly sampled type
before an arbitrary continuation. -/
theorem evalDist_bind_bijective_uniform_cross [LawfulMonad m]
    [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (mx : m α) (my : m β)
    (hα : 𝒟[mx] = uniformOn Set.univ) (hβ : 𝒟[my] = uniformOn Set.univ)
    (e : α → β) (he : Function.Bijective e) (f : β → m γ) :
    𝒟[mx >>= fun x => f (e x)] = 𝒟[my >>= f] := by
  have hmap : 𝒟[e <$> mx] = 𝒟[my] := by
    rw [evalDist_map_of_discrete, hα, hβ]
    exact map_uniformOn_univ_of_bijective Measurable.of_discrete he
  have hprogram : (mx >>= fun x => f (e x)) = (e <$> mx) >>= f := by
    simp [map_eq_bind_pure_comp, bind_assoc]
  rw [hprogram, evalDist_bind_of_discrete, hmap]
  exact (evalDist_bind_of_discrete my f).symm

/-- Two computations `mx` and `my` that do not read each other's results can be run in either
order before a continuation `f a b`. The hypothesis is that the measure of `f a b` is jointly
measurable in `(a, b)`; the computations may lose mass. -/
theorem evalDist_bind_bind_swap (mx : m α) (my : m β) (f : α → β → m γ)
    (hf : Measurable fun p : α × β => 𝒟[f p.1 p.2]) :
    𝒟[mx >>= fun a => my >>= fun b => f a b] =
      𝒟[my >>= fun b => mx >>= fun a => f a b] := by
  have hfa (a : α) : Measurable fun b => 𝒟[f a b] :=
    hf.comp (measurable_const.prodMk measurable_id)
  have hfb (b : β) : Measurable fun a => 𝒟[f a b] :=
    hf.comp (measurable_id.prodMk measurable_const)
  have hleft : Measurable fun a => 𝒟[my >>= f a] := by
    simp_rw [evalDist_bind my _ (hfa _)]
    exact Measurable.measurable_bind_left hf
  have hright : Measurable fun b => 𝒟[mx >>= fun a => f a b] := by
    simp_rw [evalDist_bind mx _ (hfb _)]
    exact Measurable.measurable_bind_left (hf.comp measurable_swap)
  rw [evalDist_bind mx _ hleft, evalDist_bind my _ hright]
  simp_rw [evalDist_bind my _ (hfa _), evalDist_bind mx _ (hfb _)]
  exact Measure.bind_comm hf

/-- Independent countable draws with measurable singletons commute before any continuation.
The selected source spaces make joint measurability automatic. -/
theorem evalDist_bind_bind_swap_of_countable [Countable α] [Countable β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (mx : m α) (my : m β) (f : α → β → m γ) :
    𝒟[mx >>= fun a => my >>= fun b => f a b] =
      𝒟[my >>= fun b => mx >>= fun a => f a b] := by
  exact evalDist_bind_bind_swap mx my f Measurable.of_discrete

/-- Move the third independent discrete draw to the front of a computation. -/
theorem evalDist_bind_bind_bind_rotate [DiscreteMeasurableSpace α]
    [DiscreteMeasurableSpace β] [DiscreteMeasurableSpace γ]
    (mx : m α) (my : m β) (mz : m γ) (f : α → β → γ → m δ)
    (hf : Measurable fun p : α × β × γ => 𝒟[f p.1 p.2.1 p.2.2]) :
    𝒟[mx >>= fun a => my >>= fun b => mz >>= fun c => f a b c] =
      𝒟[mz >>= fun c => mx >>= fun a => my >>= fun b => f a b c] := by
  simp only [evalDist_bind_of_discrete]
  exact Measure.bind_bind_bind_rotate _ _ _ hf

/-- Compare event masses after a common draw using an almost-everywhere continuation bound. -/
theorem evalDist_bind_apply_mono (mx : m α) (f g : α → m β)
    (hf : Measurable fun a => 𝒟[f a]) (hg : Measurable fun a => 𝒟[g a])
    {event : Set β} (hevent : MeasurableSet event)
    (hfg : ∀ᵐ a ∂𝒟[mx], 𝒟[f a] event ≤ 𝒟[g a] event) :
    𝒟[mx >>= f] event ≤ 𝒟[mx >>= g] event := by
  rw [evalDist_bind mx f hf, evalDist_bind mx g hg]
  exact Measure.bind_apply_mono _ _ _ hf hg hevent hfg

/-- A lower bound on continuation event masses holds after a lossless common draw. -/
theorem le_evalDist_bind_apply (mx : m α) [IsProbabilityMeasure 𝒟[mx]] (f : α → m β)
    (hf : Measurable fun a ↦ 𝒟[f a]) {event : Set β} (hevent : MeasurableSet event)
    {bound : ENNReal} (hbound : ∀ᵐ a ∂𝒟[mx], bound ≤ 𝒟[f a] event) :
    bound ≤ 𝒟[mx >>= f] event := by
  rw [evalDist_bind mx f hf, Measure.bind_apply hevent hf.aemeasurable]
  simpa only [lintegral_const, measure_univ, mul_one] using lintegral_mono_ae hbound

/-- For a discrete common draw, a pointwise continuation bound suffices. -/
theorem evalDist_bind_apply_mono_of_discrete [DiscreteMeasurableSpace α]
    (mx : m α) (f g : α → m β) {event : Set β} (hevent : MeasurableSet event)
    (hfg : ∀ a, 𝒟[f a] event ≤ 𝒟[g a] event) :
    𝒟[mx >>= f] event ≤ 𝒟[mx >>= g] event :=
  evalDist_bind_apply_mono mx f g .of_discrete .of_discrete hevent
    (Filter.Eventually.of_forall hfg)

/-- Measure domination of a prefix and of every continuation gives domination of the composed
measures, in any measurable space of final outputs. The prefix is compared under the discrete
σ-algebra on its outputs. -/
theorem evalDist_bind_le_of_le {α : Type u} {mx my : m α} {f g : α → m β}
    (hxy : (letI : MeasurableSpace α := ⊤; 𝒟[mx] ≤ 𝒟[my])) (hfg : ∀ a, 𝒟[f a] ≤ 𝒟[g a]) :
    𝒟[mx >>= f] ≤ 𝒟[my >>= g] := by
  let : MeasurableSpace α := ⊤
  rw [evalDist_bind_of_discrete, evalDist_bind_of_discrete]
  refine Measure.le_iff.mpr fun T hT => ?_
  rw [Measure.bind_apply hT Measurable.of_discrete.aemeasurable,
    Measure.bind_apply hT Measurable.of_discrete.aemeasurable]
  exact (lintegral_mono fun a => Measure.le_iff'.mp (hfg a) T).trans (lintegral_mono' hxy le_rfl)

/-- Bound an event after `mx >>= f` by splitting on a bad set of intermediate results: the
probability is at most `ε₁ + ε₂` when `mx` lands in `bad` with probability at most `ε₁` and every
continuation from outside `bad` reaches the event with probability at most `ε₂`. -/
theorem evalDist_bind_apply_le_add_of_bad (mx : m α) (f : α → m β)
    (hf : Measurable fun a => 𝒟[f a]) {bad : Set α} (hbad : MeasurableSet bad)
    {event : Set β} (hevent : MeasurableSet event) {ε₁ ε₂ : ENNReal}
    (hbadBound : 𝒟[mx] bad ≤ ε₁) (hgood : ∀ a, a ∉ bad → 𝒟[f a] event ≤ ε₂) :
    𝒟[mx >>= f] event ≤ ε₁ + ε₂ := by
  rw [evalDist_bind mx f hf]
  exact Measure.bind_apply_le_add_of_bad _ _ hf hbad hevent hbadBound hgood

/-- Charge a bad intermediate event and integrate an almost-everywhere continuation bound. -/
theorem evalDist_bind_apply_le_add_lintegral_of_bad (mx : m α) (f : α → m β)
    (hf : Measurable fun a => 𝒟[f a]) {bad : Set α} (hbad : MeasurableSet bad)
    {event : Set β} (hevent : MeasurableSet event) (bound : α → ENNReal) {ε : ENNReal}
    (hgood : ∀ᵐ a ∂𝒟[mx], a ∉ bad → 𝒟[f a] event ≤ bound a + ε) :
    𝒟[mx >>= f] event ≤ 𝒟[mx] bad + ε + ∫⁻ a, bound a ∂𝒟[mx] := by
  rw [evalDist_bind mx f hf]
  exact Measure.bind_apply_le_add_lintegral_of_bad _ _ hf hbad hevent hgood

/-- Compare two continuations that agree outside a bad set. If, for almost every intermediate
result `a` outside `bad`, the event is at most `ε` more likely after `f a` than after `g a`, then
the event after `mx >>= f` is at most the event after `mx >>= g` plus the mass of `bad` under
`𝒟[mx]` plus `ε`. -/
theorem evalDist_bind_apply_le_add_of_disagree (mx : m α) (f g : α → m β)
    (hf : Measurable fun a => 𝒟[f a]) (hg : Measurable fun a => 𝒟[g a])
    {bad : Set α} (hbad : MeasurableSet bad)
    {event : Set β} (hevent : MeasurableSet event) {ε : ENNReal}
    (hgood : ∀ᵐ a ∂𝒟[mx], a ∉ bad → 𝒟[f a] event ≤ 𝒟[g a] event + ε) :
    𝒟[mx >>= f] event ≤ 𝒟[mx >>= g] event + 𝒟[mx] bad + ε := by
  rw [evalDist_bind mx f hf, evalDist_bind mx g hg]
  exact Measure.bind_apply_le_add_of_disagree _ _ _ hf hg hbad hevent hgood

/-! ## Reachability and measurable observations -/

namespace evalDist

variable [LawfulMonad m] [MonadAttach m] [WeaklyLawfulMonadAttach m]

/-- A measurable predicate that holds on every possible output holds almost everywhere under
`𝒟[mx]`. The possible outputs are `support mx`, given by `MonadAttach`. Weak lawfulness lets
`support mx` contain values that `mx` never returns, and the predicate must hold on those too.

The proof writes `mx` as the map of `MonadAttach.attach mx` along `Subtype.val`. -/
theorem ae_of_forall_mem_support (mx : m α) (p : α → Prop)
    (hp : MeasurableSet {x | p x}) (h : ∀ x ∈ support mx, p x) :
    ∀ᵐ x ∂𝒟[mx], p x := by
  rw [← WeaklyLawfulMonadAttach.map_attach (x := mx),
    evalDist_map (MonadAttach.attach mx) measurable_subtypeVal,
    ae_map_iff measurable_subtypeVal.aemeasurable hp]
  exact Filter.Eventually.of_forall fun x ↦ h x.val x.property

/-- A measurable event containing no possible output has zero successful mass. -/
theorem apply_eq_zero_of_disjoint_support (mx : m α) {event : Set α}
    (hevent : MeasurableSet event) (h : ∀ x ∈ support mx, x ∉ event) :
    𝒟[mx] event = 0 := by
  simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using
    ae_of_forall_mem_support mx (fun x ↦ x ∉ event) hevent.compl h

end evalDist

namespace EvalDistEq

variable {m : Type → Type v} [Monad m] [LawfulMonad m] [EvalDistSemantics m]
  [LawfulEvalDistSemantics m] [MonadAttach m] [WeaklyLawfulMonadAttach m] {α β γ : Type}

/-- Suppose that `mx`, with `φ` applied to its output, has the distribution of `my`. Suppose also
that at every possible output `a` of `mx` the continuation `f a` has the distribution of `g (φ a)`.
Then `mx >>= f` and `my >>= g` are equal in distribution. The computations may live in different
monads. -/
theorem bind_of_map_of_support {m' : Type → Type w} [Monad m'] [LawfulMonad m']
    [EvalDistSemantics m'] [LawfulEvalDistSemantics m'] {mx : m α} {my : m' γ} {φ : α → γ}
    (h : EvalDistEq (φ <$> mx) my) {f : α → m β} {g : γ → m' β}
    (hfg : ∀ a ∈ support mx, EvalDistEq (f a) (g (φ a))) : EvalDistEq (mx >>= f) (my >>= g) := by
  let : MeasurableSpace α := ⊤
  let : MeasurableSpace β := ⊤
  let : MeasurableSpace γ := ⊤
  refine .of_evalDist_eq ?_
  rw [evalDist_bind_of_discrete, evalDist_bind_of_discrete, ← h.evalDist_eq,
    evalDist_map _ Measurable.of_discrete,
    Measure.bind_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
  exact Measure.bind_congr_right <| evalDist.ae_of_forall_mem_support _ _ .of_discrete
    fun a ha ↦ (hfg a ha).evalDist_eq

/-- Continuations that are equal in distribution at every possible output of `mx` give binds that
are equal in distribution. -/
theorem bind_congr_of_support (mx : m α) {f g : α → m β}
    (h : ∀ a ∈ support mx, EvalDistEq (f a) (g a)) : EvalDistEq (mx >>= f) (mx >>= g) :=
  bind_of_map_of_support (φ := id) (by rw [id_map]) h

end EvalDistEq

/-! ## Expectations bounded on the support, and Markov's inequality -/

/-- Two scalar observations that are ordered at every output in the support are ordered in
expectation. -/
theorem lintegral_id_evalDist_map_mono_of_mem_support {m : Type → Type v} [Monad m]
    [LawfulMonad m] [MonadAttach m] [WeaklyLawfulMonadAttach m] [EvalDistSemantics m]
    [LawfulEvalDistSemantics m] {α : Type} (mx : m α) {f g : α → ENNReal}
    (h : ∀ x ∈ support mx, f x ≤ g x) : ∫⁻ r, r ∂𝒟[f <$> mx] ≤ ∫⁻ r, r ∂𝒟[g <$> mx] := by
  let _ : MeasurableSpace α := ⊤
  simpa only [lintegral_id_evalDist_map] using
    lintegral_mono_ae (evalDist.ae_of_forall_mem_support mx _ MeasurableSet.of_discrete h)

/-- A bound on a scalar observation at every output in the support bounds its expectation. -/
theorem lintegral_id_evalDist_map_le_of_le_of_mem_support {m : Type → Type v} [Monad m]
    [LawfulMonad m] [MonadAttach m] [WeaklyLawfulMonadAttach m] [EvalDistSemantics m]
    [LawfulEvalDistSemantics m] {α : Type} (mx : m α) {f : α → ENNReal} {c : ENNReal}
    (hf : ∀ x ∈ support mx, f x ≤ c) : ∫⁻ r, r ∂𝒟[f <$> mx] ≤ c :=
  (lintegral_id_evalDist_map_mono_of_mem_support mx hf).trans
    (lintegral_id_evalDist_map_le_of_le _ fun _ => le_rfl)

/-- **Markov's inequality for a scalar observation.**  An event on which the observation is at
least `1` has probability at most the observation's expectation. -/
theorem prEvent_le_lintegral_id_evalDist_map {m : Type → Type v} [Monad m] [LawfulMonad m]
    [EvalDistSemantics m] [LawfulEvalDistSemantics m] {α : Type} (mx : m α) {p : α → Prop}
    {f : α → ENNReal} (hpf : ∀ x, p x → 1 ≤ f x) :
    Pr{let x ← mx}[p x] ≤ ∫⁻ r, r ∂𝒟[f <$> mx] := by
  let _ : MeasurableSpace α := ⊤
  rw [prEvent_eq_evalDist_of_discrete, lintegral_id_evalDist_map]
  exact meas_le_lintegral₀ Measurable.of_discrete.aemeasurable hpf

/-! ## Commuting draws inside an event -/

/-- Independent draws commute inside an event when the first draw has a countable output type.
The second output type is arbitrary and needs no measurable structure. -/
theorem prEvent_bind_bind_swap_of_countable_left {m : Type → Type v} [Monad m] [LawfulMonad m]
    [EvalDistSemantics m] [LawfulEvalDistSemantics m] {α β : Type} [Countable α] (mx : m α)
    (my : m β) (p : α → β → Prop) :
    Pr{let a ← mx; let b ← my}[p a b] = Pr{let b ← my; let a ← mx}[p a b] := by
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSpace β := ⊤
  rw [prEvent_def, prEvent_def]
  simp only [← bind_pure_comp]
  exact congrArg (· {True}) <| evalDist_bind_bind_swap mx my (fun a b ↦ pure (p a b))
    (measurable_from_prod_countable_right fun _ ↦ Measurable.of_discrete)
