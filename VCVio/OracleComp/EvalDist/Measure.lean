/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
public import VCVio.OracleComp.Support
public import VCVio.EvalDist.Monad.Measure
public import VCVio.OracleComp.EvalDist.AnswerMeasure
public import VCVio.EvalDist.Monad.Option
public import VCVio.EvalDist.EvalDistEq
import VCVio.EvalDist.FiniteSupport
import ToCslib.Probability.UniformOn
import ToMathlib.MeasureTheory.Measure.Bounds

/-!
# Output measures and possible outputs of oracle computations

This file relates the output measure `𝒟[mx]` of an oracle computation, given by answer measures
`OracleSpec.AnswerMeasure spec` (see `VCVio/OracleComp/EvalDist/AnswerMeasure.lean`), to its
possible outputs `support mx`. The support is the set of outputs that `mx` returns for some
answers to its queries. It does not depend on the answer measures.

A comparison of two continuations needs to hold only on the possible outputs of a common prefix:
if `f a` and `g a` have the same output measure for every `a ∈ support mx`, then so do
`mx >>= f` and `mx >>= g`, and the same holds for bounds on events and integrals. These lemmas
hold for any answer measures, also ones that give some answers probability zero: the proofs go
by induction on the computation. Likewise, computations with equal output measures under every
measurable structure on their outputs can be interchanged before a common continuation.

When every answer has positive probability under its answer measure, the possible outputs are
exactly the outputs of positive probability. Uniform answer measures
(`OracleSpec.UniformAnswerMeasure`) satisfy this condition. Under them, an event has probability
one, zero or positive exactly when it holds on all, none or some possible outputs, and
computations equal in distribution have the same possible outputs. The lemmas
`OracleComp.OptionT.prEvent_mk_eq_one_iff` and its variants state the same for `OptionT.mk mx`,
whose events concern only the outputs `some x`. A union of events indexed by any set `T`, each
of probability at most `ε`, has probability at most `ε * T.encard`.

The file also shows that two independent oracle computations can be run in either order, that
oracle computations never fail, and that the probability of an event does not depend on the
measurable structure on the output type in which it is measurable.

## Main statements

* `OracleComp.evalDist_bind_congr_of_support`: continuations with equal output measures on the
  possible outputs of the prefix give equal output measures after the bind.
* `OracleComp.evalDist_bind_bind_swap`: independent oracle computations can be run in either
  order, for countable answer types.
* `OracleComp.mem_support_iff_evalDist_singleton_pos`: under uniform answer measures, `x` is a
  possible output exactly when it has positive probability.
* `OracleComp.prEvent_eq_one_iff`: under uniform answer measures, an event has probability one
  exactly when it holds on every possible output.
* `OracleComp.prEvent_exists_mem_le_encard_mul`: the union bound over a set of indices.
* `OracleComp.prFail_eq_zero`: under answer measures, oracle computations never fail.
* `OracleComp.evalDist_apply_eq_top_apply`: the probability of an event is the same under any
  measurable structure in which it is measurable.
-/

public section

open OracleComp OracleSpec MeasureTheory ProbabilityTheory
open scoped ENNReal

universe u v

namespace OracleComp

/-- Equal continuation measures at every possible output give equal composed measures. -/
theorem evalDist_bind_congr_of_support {ι : Type u} {α β : Type} {spec : OracleSpec.{u, 0} ι}
    [MeasurableSpace β]
    [EvalDistSemantics (OracleComp spec)] [LawfulEvalDistSemantics (OracleComp spec)]
    (mx : OracleComp spec α) (f g : α → OracleComp spec β)
    (h : ∀ a ∈ support mx, 𝒟[f a] = 𝒟[g a]) :
    𝒟[mx >>= f] = 𝒟[mx >>= g] := by
  induction mx using OracleComp.inductionOn with
  | pure a => simpa only [pure_bind] using h a (by simp)
  | query_bind t k ih =>
    let : MeasurableSpace (spec.Range t) := ⊤
    rw [bind_assoc, bind_assoc, evalDist_bind_of_discrete, evalDist_bind_of_discrete]
    apply Measure.bind_congr_right
    apply Filter.Eventually.of_forall
    intro u
    exact ih u fun a ha => h a ((MonadAttach.mem_support_bind).mpr ⟨u, by simp, ha⟩)

/-- Computations with equal measures under every measurable structure on their outputs have
equal measures after a common continuation. -/
theorem evalDist_bind_congr_left_of_forall {ι : Type u} {α β : Type}
    {spec : OracleSpec.{u, 0} ι} [EvalDistSemantics (OracleComp spec)]
    [LawfulEvalDistSemantics (OracleComp spec)] [MeasurableSpace β] {mx my : OracleComp spec α}
    (h : ∀ [MeasurableSpace α], 𝒟[mx] = 𝒟[my]) (f : α → OracleComp spec β) :
    𝒟[mx >>= f] = 𝒟[my >>= f] := by
  let : MeasurableSpace α := ⊤
  rw [evalDist_bind_of_discrete, evalDist_bind_of_discrete, h]

private theorem evalDist_query_bind_bind_swap
    {ι : Type u} {β γ : Type} {spec : OracleSpec.{u, 0} ι}
    [∀ t, Countable (spec.Range t)]
    [OracleSpec.AnswerMeasure spec] [MeasurableSpace γ]
    (t : spec.Domain) (my : OracleComp spec β) (f : spec.Range t → β → OracleComp spec γ) :
    𝒟[query t >>= fun a ↦ my >>= fun b ↦ f a b] =
      𝒟[my >>= fun b ↦ query t >>= fun a ↦ f a b] := by
  induction my using OracleComp.inductionOn with
  | pure b => simp only [pure_bind]
  | query_bind s l ih =>
    let : MeasurableSpace (spec.Range t) := ⊤
    let : MeasurableSpace (spec.Range s) := ⊤
    simp only [bind_assoc]
    calc
      _ = 𝒟[query s >>= fun v ↦ query t >>= fun a ↦ l v >>= fun b ↦ f a b] :=
        _root_.evalDist_bind_bind_swap (query t) (query s)
          (fun a v ↦ l v >>= fun b ↦ f a b) Measurable.of_discrete
      _ = _ := evalDist_bind_congr_of_support (query s) _ _ fun v _ ↦ ih v

/-- Independent oracle computations can be run in either order: running `mx` and then `my`
gives the same output measure as running `my` and then `mx`, for any continuation `f` of both
results. The answer types must be countable. The result types of `mx` and `my` need neither
countability nor measurable-space instances. -/
theorem evalDist_bind_bind_swap
    {ι : Type u} {α β γ : Type} {spec : OracleSpec.{u, 0} ι}
    [∀ t, Countable (spec.Range t)]
    [OracleSpec.AnswerMeasure spec] [MeasurableSpace γ]
    (mx : OracleComp spec α) (my : OracleComp spec β) (f : α → β → OracleComp spec γ) :
    𝒟[mx >>= fun a ↦ my >>= fun b ↦ f a b] =
      𝒟[my >>= fun b ↦ mx >>= fun a ↦ f a b] := by
  induction mx using OracleComp.inductionOn with
  | pure a => simp only [pure_bind]
  | query_bind t k ih =>
    simp only [bind_assoc]
    calc
      _ = 𝒟[query t >>= fun v ↦ my >>= fun b ↦ k v >>= fun a ↦ f a b] :=
        evalDist_bind_congr_of_support (query t) _ _ fun v _ ↦ ih v
      _ = _ := evalDist_query_bind_bind_swap t my (fun v b ↦ k v >>= fun a ↦ f a b)

/-- Independent oracle computations can be run in either order under uniform answer measures.
Uniformity implies that the answer types are finite, hence countable. -/
theorem evalDist_bind_bind_swap_of_uniform
    {ι : Type u} {α β γ : Type} {spec : OracleSpec.{u, 0} ι}
    [OracleSpec.UniformAnswerMeasure spec]
    [MeasurableSpace γ]
    (mx : OracleComp spec α) (my : OracleComp spec β) (f : α → β → OracleComp spec γ) :
    𝒟[mx >>= fun a ↦ my >>= fun b ↦ f a b] =
      𝒟[my >>= fun b ↦ mx >>= fun a ↦ f a b] :=
  have : ∀ t, Countable (spec.Range t) := fun t ↦
    have := OracleSpec.UniformAnswerMeasure.finite_range (spec := spec) t
    Finite.to_countable
  evalDist_bind_bind_swap mx my f

/-- Independent oracle computations can be run in either order under uniform answer measures,
as an equality in distribution. -/
theorem EvalDistEq.bind_bind_swap
    {ι : Type u} {α β γ : Type} {spec : OracleSpec.{u, 0} ι}
    [OracleSpec.UniformAnswerMeasure spec]
    (mx : OracleComp spec α) (my : OracleComp spec β) (f : α → β → OracleComp spec γ) :
    (mx >>= fun a ↦ my >>= fun b ↦ f a b) =ᵈ (my >>= fun b ↦ mx >>= fun a ↦ f a b) :=
  let : MeasurableSpace γ := ⊤
  _root_.EvalDistEq.of_evalDist_eq (evalDist_bind_bind_swap_of_uniform mx my f)

/-- Independent oracle computations commute before an event of their continuation. -/
theorem prEvent_bind_bind_swap
    {ι : Type u} {α β : Type} {spec : OracleSpec.{u, 0} ι}
    [∀ t, Countable (spec.Range t)]
    [OracleSpec.AnswerMeasure spec]
    (mx : OracleComp spec α) (my : OracleComp spec β) (f : α → β → OracleComp spec Prop) :
    prEvent (mx >>= fun a ↦ my >>= fun b ↦ f a b) =
      prEvent (my >>= fun b ↦ mx >>= fun a ↦ f a b) := by
  rw [prEvent_def, prEvent_def, evalDist_bind_bind_swap]

/-- Independent oracle computations commute inside an event of their two outputs, the normal
form of `Pr{let a ← mx; let b ← my}[p a b]`, a bind followed by a map of the selector. Only the
query answers must be countable; the two output types need neither countability nor a
measurable structure. -/
theorem prEvent_bind_map_swap
    {ι : Type u} {α β : Type} {spec : OracleSpec.{u, 0} ι}
    [∀ t, Countable (spec.Range t)]
    [OracleSpec.AnswerMeasure spec]
    (mx : OracleComp spec α) (my : OracleComp spec β) (p : α → β → Prop) :
    Pr{let a ← mx; let b ← my}[p a b] = Pr{let b ← my; let a ← mx}[p a b] := by
  simp only [← bind_pure_comp]
  exact prEvent_bind_bind_swap mx my fun a b ↦ pure (p a b)

/-- Independent oracle computations commute before an event of their continuation under a uniform
oracle specification. -/
theorem prEvent_bind_bind_swap_of_uniform
    {ι : Type u} {α β : Type} {spec : OracleSpec.{u, 0} ι}
    [OracleSpec.UniformAnswerMeasure spec]
    (mx : OracleComp spec α) (my : OracleComp spec β) (f : α → β → OracleComp spec Prop) :
    prEvent (mx >>= fun a ↦ my >>= fun b ↦ f a b) =
      prEvent (my >>= fun b ↦ mx >>= fun a ↦ f a b) := by
  rw [prEvent_def, prEvent_def, evalDist_bind_bind_swap_of_uniform]

/-- If the expected value of `v` under `f a` is at most the expected value of `w` under `g a` for
every possible output `a` of `mx`, the same holds for `mx >>= f` and `mx >>= g`. The result type
of `mx` needs no measurable-space instance. -/
theorem lintegral_evalDist_bind_mono_of_support
    {ι : Type u} {α β γ : Type} {spec : OracleSpec.{u, 0} ι}
    [OracleSpec.AnswerMeasure spec]
    [MeasurableSpace β] [MeasurableSpace γ]
    (mx : OracleComp spec α) (f : α → OracleComp spec β) (g : α → OracleComp spec γ)
    {v : β → ENNReal} {w : γ → ENNReal} (hv : Measurable v) (hw : Measurable w)
    (hfg : ∀ a ∈ support mx, (∫⁻ y, v y ∂𝒟[f a]) ≤ ∫⁻ z, w z ∂𝒟[g a]) :
    (∫⁻ y, v y ∂𝒟[mx >>= f]) ≤ ∫⁻ z, w z ∂𝒟[mx >>= g] := by
  induction mx using OracleComp.inductionOn with
  | pure a => simpa only [pure_bind] using hfg a (by simp)
  | query_bind t k ih =>
    let : MeasurableSpace (spec.Range t) := ⊤
    rw [bind_assoc, bind_assoc, lintegral_evalDist_bind_of_discrete _ _ hv,
      lintegral_evalDist_bind_of_discrete _ _ hw]
    exact lintegral_mono fun u ↦ ih u fun a ha ↦
      hfg a (MonadAttach.mem_support_bind.mpr ⟨u, by simp, ha⟩)

/-- If an event has probability under `f a` at most its probability under `g a` for every
possible output `a` of `mx`, the same holds after binding with `mx`. It specializes
`evalDist_bind_apply_mono`, whose hypothesis must hold almost surely; here the hypothesis on
`support mx` suffices. -/
theorem evalDist_bind_apply_mono_of_support
    {ι : Type u} {α β : Type} {spec : OracleSpec.{u, 0} ι}
    [OracleSpec.AnswerMeasure spec]
    [MeasurableSpace β]
    (mx : OracleComp spec α) (f g : α → OracleComp spec β)
    {event : Set β} (hevent : MeasurableSet event)
    (hfg : ∀ a ∈ support mx, 𝒟[f a] event ≤ 𝒟[g a] event) :
    𝒟[mx >>= f] event ≤ 𝒟[mx >>= g] event := by
  induction mx using OracleComp.inductionOn with
  | pure a => simpa only [pure_bind] using hfg a (by simp)
  | query_bind t k ih =>
    let : MeasurableSpace (spec.Range t) := ⊤
    rw [bind_assoc, bind_assoc, evalDist_bind_of_discrete, evalDist_bind_of_discrete,
      Measure.bind_apply hevent Measurable.of_discrete.aemeasurable,
      Measure.bind_apply hevent Measurable.of_discrete.aemeasurable]
    exact lintegral_mono fun u ↦ ih u fun a ha ↦
      hfg a (MonadAttach.mem_support_bind.mpr ⟨u, by simp, ha⟩)

/-- A bound `𝒟[f a] event ≤ 𝒟[g a] event + 𝒟[h a] event` at every possible output `a` of `mx`
gives the same bound after binding with `mx`. The result type of `mx` needs no measurable-space
instance. -/
theorem evalDist_bind_apply_le_add_of_support
    {ι : Type u} {α β : Type} {spec : OracleSpec.{u, 0} ι}
    [OracleSpec.AnswerMeasure spec]
    [MeasurableSpace β]
    (mx : OracleComp spec α) (f g h : α → OracleComp spec β)
    {event : Set β} (hevent : MeasurableSet event)
    (hfg : ∀ a ∈ support mx, 𝒟[f a] event ≤ 𝒟[g a] event + 𝒟[h a] event) :
    𝒟[mx >>= f] event ≤ 𝒟[mx >>= g] event + 𝒟[mx >>= h] event := by
  induction mx using OracleComp.inductionOn with
  | pure a => simpa only [pure_bind] using hfg a (by simp)
  | query_bind t k ih =>
    let : MeasurableSpace (spec.Range t) := ⊤
    simp only [bind_assoc, evalDist_bind_of_discrete,
      Measure.bind_apply hevent Measurable.of_discrete.aemeasurable]
    calc
      _ ≤ ∫⁻ x, (𝒟[k x >>= g] event + 𝒟[k x >>= h] event) ∂𝒟[query t] :=
        lintegral_mono fun x ↦ ih x fun a ha ↦
          hfg a (MonadAttach.mem_support_bind.mpr ⟨x, by simp, ha⟩)
      _ = _ := lintegral_add_left Measurable.of_discrete _

/-- **Up to a bad event, for a test followed by a check.** After a common computation `mx`, if the
test `win a` implies the test `win' a` at every reachable `a` where `bad a` is false, then the
probability that `win a` holds and the check `check a` succeeds is at most the same probability for
`win'` plus the probability of `bad`. -/
theorem evalDist_bind_and_le_add_of_not_bad
    {ι : Type u} {α : Type} {spec : OracleSpec.{u, 0} ι} [OracleSpec.AnswerMeasure spec]
    (mx : OracleComp spec α) (check : α → OracleComp spec Bool) (bad win win' : α → Bool)
    (hwin : ∀ a ∈ support mx, bad a = false → win a = true → win' a = true) :
    𝒟[mx >>= fun a => do
        let v ← check a
        return (win a && v)] {true} ≤
      𝒟[mx >>= fun a => do
          let v ← check a
          return (win' a && v)] {true} +
        𝒟[mx >>= fun a => pure (bad a)] {true} := by
  refine evalDist_bind_apply_le_add_of_support _ _ _ _ (measurableSet_singleton true)
    fun a ha => ?_
  cases hc : bad a
  · rw [evalDist_pure, show Measure.dirac false {true} = 0 by simp, add_zero]
    refine evalDist_bind_apply_mono_of_support _ _ _ (measurableSet_singleton true)
      fun v _ => ?_
    cases hw : win a
    · cases v <;> cases win' a <;> simp
    · simp [hwin a ha hc hw]
  · rw [evalDist_pure, Measure.dirac_apply_of_mem (Set.mem_singleton _)]
    exact prob_le_one.trans le_add_self

/-- A lower bound `r` on the probability of an event under `f a`, for every possible output `a`
of `mx`, is a lower bound after binding with `mx`. The result type of `mx` needs no
measurable-space instance. -/
theorem le_evalDist_bind_apply_of_support
    {ι : Type u} {α β : Type} {spec : OracleSpec.{u, 0} ι}
    [OracleSpec.AnswerMeasure spec]
    [MeasurableSpace β]
    (mx : OracleComp spec α) (f : α → OracleComp spec β)
    {event : Set β} (hevent : MeasurableSet event) {r : ℝ≥0∞}
    (h : ∀ a ∈ support mx, r ≤ 𝒟[f a] event) :
    r ≤ 𝒟[mx >>= f] event := by
  induction mx using OracleComp.inductionOn with
  | pure a => simpa only [pure_bind] using h a (by simp)
  | query_bind t k ih =>
    let : MeasurableSpace (spec.Range t) := ⊤
    rw [bind_assoc, evalDist_bind_of_discrete,
      Measure.bind_apply hevent Measurable.of_discrete.aemeasurable]
    calc
      r = ∫⁻ _u, r ∂𝒟[(query t : OracleComp spec (spec.Range t))] := by
        rw [lintegral_const, evalDist_apply_univ_eq_one, mul_one]
      _ ≤ _ := lintegral_mono fun u ↦ ih u fun a ha ↦
        h a (MonadAttach.mem_support_bind.mpr ⟨u, by simp, ha⟩)

/-- Continuations that give an event the same probability at every possible output of `mx` give
it the same probability after binding with `mx`. The result type of `mx` needs no
measurable-space instance. -/
theorem evalDist_bind_apply_congr_of_support
    {ι : Type u} {α β : Type} {spec : OracleSpec.{u, 0} ι}
    [OracleSpec.AnswerMeasure spec]
    [MeasurableSpace β]
    (mx : OracleComp spec α) (f g : α → OracleComp spec β)
    {event : Set β} (hevent : MeasurableSet event)
    (h : ∀ a ∈ support mx, 𝒟[f a] event = 𝒟[g a] event) :
    𝒟[mx >>= f] event = 𝒟[mx >>= g] event :=
  le_antisymm
    (evalDist_bind_apply_mono_of_support mx f g hevent fun a ha ↦ (h a ha).le)
    (evalDist_bind_apply_mono_of_support mx g f hevent fun a ha ↦ (h a ha).ge)

/-- Comparing the events of continuations on every possible output compares the
composed events. -/
theorem prEvent_bind_mono_of_support
    {ι : Type u} {α : Type} {spec : OracleSpec.{u, 0} ι}
    [OracleSpec.AnswerMeasure spec]
    (mx : OracleComp spec α) (f g : α → OracleComp spec Prop)
    (h : ∀ a ∈ support mx, prEvent (f a) ≤ prEvent (g a)) :
    prEvent (mx >>= f) ≤ prEvent (mx >>= g) := by
  simp only [prEvent_def] at h ⊢
  exact evalDist_bind_apply_mono_of_support mx f g (measurableSet_singleton True) h

/-- Continuation events with equal probability on every possible output give equal
composed event probabilities. The common result needs no measurable space. -/
theorem prEvent_bind_congr_of_support
    {ι : Type u} {α : Type} {spec : OracleSpec.{u, 0} ι}
    [OracleSpec.AnswerMeasure spec]
    (mx : OracleComp spec α) (f g : α → OracleComp spec Prop)
    (h : ∀ a ∈ support mx, prEvent (f a) = prEvent (g a)) :
    prEvent (mx >>= f) = prEvent (mx >>= g) := by
  simp only [prEvent_def] at h ⊢
  exact evalDist_bind_apply_congr_of_support mx f g (measurableSet_singleton True) h

/-- Continuations equal in distribution on every possible output of a common draw
give binds equal in distribution. -/
theorem EvalDistEq.bind_congr_of_support
    {ι : Type u} {α β : Type} {spec : OracleSpec.{u, 0} ι}
    [OracleSpec.AnswerMeasure spec]
    (mx : OracleComp spec α) {f g : α → OracleComp spec β}
    (h : ∀ a ∈ support mx, f a =ᵈ g a) : mx >>= f =ᵈ mx >>= g :=
  _root_.EvalDistEq.of_forall_prEvent_eq fun p ↦ by
    rw [map_bind, map_bind]
    exact prEvent_bind_congr_of_support mx _ _ fun a ha ↦ (h a ha).prEvent_eq p

/-- Almost-sure probability-one continuation events remain probability one after sequencing a
lossless oracle computation. -/
theorem evalDist_bind_apply_eq_one_of_ae
    {ι : Type u} {α β : Type v} {spec : OracleSpec.{u, v} ι}
    [OracleSpec.AnswerMeasure spec]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] [MeasurableSpace β]
    (mx : OracleComp spec α) (f : α → OracleComp spec β)
    {event : Set β} (hevent : MeasurableSet event)
    (h : ∀ᵐ a ∂𝒟[mx], 𝒟[f a] event = 1) :
    𝒟[mx >>= f] event = 1 := by
  rw [evalDist_bind_of_discrete,
    Measure.bind_apply hevent Measurable.of_discrete.aemeasurable,
    lintegral_congr_ae h, lintegral_const, evalDist_apply_univ_eq_one, one_mul]

/-- When every answer has positive probability under its answer measure, the possible outputs of
`mx` are exactly the outputs of positive probability. The hypothesis is about the answer measures;
it does not follow from finiteness of the answer types. -/
theorem mem_support_iff_evalDist_singleton_pos_of_fullSupport
    {ι : Type u} {spec : OracleSpec.{u, v} ι}
    [OracleSpec.AnswerMeasure spec]
    (hfull : ∀ t (u : spec.Range t),
      0 < OracleSpec.AnswerMeasure.toMeasure t {u})
    {α : Type v} [MeasurableSpace α] [MeasurableSingletonClass α]
    (mx : OracleComp spec α) (x : α) :
    x ∈ support mx ↔ 0 < 𝒟[mx] {x} := by
  induction mx using OracleComp.inductionOn with
  | pure a =>
      rw [mem_support_pure_iff]
      change x = a ↔ 0 < (Measure.dirac a) {x}
      constructor
      · intro h
        subst x
        simp
      · intro h
        have ha : a ∈ ({x} : Set α) := by
          by_contra hn
          rw [Measure.dirac_apply a {x}, Set.indicator_of_notMem hn] at h
          exact (not_lt_of_ge le_rfl) h
        exact (Set.mem_singleton_iff.mp ha).symm
  | query_bind t k ih =>
      let : MeasurableSpace (spec.Range t) := ⊤
      rw [MonadAttach.mem_support_bind]
      change (∃ u, u ∈ support (query t : OracleComp spec _) ∧ x ∈ support (k u)) ↔
        0 < 𝒟[(query t : OracleComp spec _) >>= k] {x}
      rw [evalDist_bind_of_discrete,
        Measure.bind_apply (measurableSet_singleton x)
          (Measurable.of_discrete).aemeasurable,
        evalDist_query, MeasureTheory.trim_eq_self,
        lintegral_pos_iff_support (Measurable.of_discrete)]
      constructor
      · rintro ⟨u, _, hu⟩
        apply lt_of_lt_of_le (hfull t u)
        apply measure_mono
        intro v hv
        have h : v = u := Set.mem_singleton_iff.mp hv
        subst v
        exact ne_of_gt ((ih u).1 hu)
      · intro hpos
        have hs : (Function.support fun u => 𝒟[k u] {x}).Nonempty := by
          by_contra hn
          have he : (Function.support fun u => 𝒟[k u] {x}) = ∅ :=
            Set.not_nonempty_iff_eq_empty.mp hn
          rw [he, measure_empty] at hpos
          exact (not_lt_of_ge le_rfl) hpos
        obtain ⟨u, hu⟩ := hs
        exact ⟨u, mem_support_query t u, (ih u).2 (pos_iff_ne_zero.mpr hu)⟩

/-- When every answer has positive probability under its answer measure, an event has
probability one exactly when it contains every possible output. -/
theorem evalDist_apply_setOf_eq_one_iff_forall_mem_support_of_fullSupport
    {ι : Type u} {α : Type v} {spec : OracleSpec.{u, v} ι}
    [OracleSpec.AnswerMeasure spec]
    (hfull : ∀ t (u : spec.Range t),
      0 < OracleSpec.AnswerMeasure.toMeasure t {u})
    [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (mx : OracleComp spec α) (p : α → Prop) :
    𝒟[mx] {x | p x} = 1 ↔ ∀ x ∈ support mx, p x := by
  rw [← MeasureTheory.ae_iff_prob_eq_one Measurable.of_discrete]
  constructor
  · intro hp x hx
    by_contra hpx
    have hxzero : 𝒟[mx] {x} = 0 :=
      measure_mono_null (by
        intro y hy
        simpa [Set.mem_singleton_iff.mp hy] using hpx)
        (MeasureTheory.ae_iff.mp hp)
    exact (ne_of_gt
      ((mem_support_iff_evalDist_singleton_pos_of_fullSupport hfull mx x).mp hx)) hxzero
  · exact evalDist.ae_of_forall_mem_support mx p MeasurableSet.of_discrete

/-- Under uniform answer measures, `x` is a possible output of `mx` exactly when it has positive
probability. -/
theorem mem_support_iff_evalDist_singleton_pos
    {ι : Type u} {spec : OracleSpec.{u, v} ι}
    [OracleSpec.UniformAnswerMeasure spec]
    {α : Type v} [MeasurableSpace α] [MeasurableSingletonClass α]
    (mx : OracleComp spec α) (x : α) :
    x ∈ support mx ↔ 0 < 𝒟[mx] {x} :=
  mem_support_iff_evalDist_singleton_pos_of_fullSupport
    (fun t u => OracleSpec.UniformAnswerMeasure.toMeasure_singleton_pos t u) mx x

/-- Under uniform answer measures, an event has probability one exactly when it contains every
possible output. It is not a default `grind` rule: its unbounded support quantifier
saturates `grind`. -/
theorem evalDist_apply_setOf_eq_one_iff_forall_mem_support
    {ι : Type u} {α : Type v} {spec : OracleSpec.{u, v} ι}
    [OracleSpec.UniformAnswerMeasure spec]
    [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (mx : OracleComp spec α) (p : α → Prop) :
    𝒟[mx] {x | p x} = 1 ↔ ∀ x ∈ support mx, p x :=
  evalDist_apply_setOf_eq_one_iff_forall_mem_support_of_fullSupport
    (fun t u => OracleSpec.UniformAnswerMeasure.toMeasure_singleton_pos t u) mx p

/-! ## Events in `Pr{}` form -/

section measureSpec

variable {ι : Type u} {spec : OracleSpec.{u, 0} ι}
  [OracleSpec.AnswerMeasure spec] {α : Type}

/-- Under answer measures, an oracle computation returns with probability one. The law takes
precedence over the event laws of particular computations, such as the uniform counting law. -/
@[simp↓ high + 1, grind =]
theorem prEvent_true_eq_one (mx : OracleComp spec α) : Pr{let _ ← mx}[True] = 1 := by
  let : MeasurableSpace α := ⊤
  rw [prEvent_eq_evalDist_of_discrete]
  simp

/-- The complement of an event has the remaining probability: oracle computations never fail. -/
theorem prEvent_not_eq_one_sub (mx : OracleComp spec α) (p : α → Prop) :
    Pr{let x ← mx}[¬ p x] = 1 - Pr{let x ← mx}[p x] := by
  have h := prEvent_add_prEvent_not_eq_prEvent_true mx p
  rw [prEvent_true_eq_one] at h
  exact ENNReal.eq_sub_of_add_eq (prEvent_ne_top _) (by rw [add_comm]; exact h)

/-- Under answer measures, oracle computations never fail. -/
@[simp, grind =]
theorem prFail_eq_zero (mx : OracleComp spec α) : prFail mx = 0 := by
  simp [prFail_def]

/-- Running `mx` and discarding its result leaves the probability of the event unchanged. -/
theorem prEvent_bind_const (mx : OracleComp spec α) (my : OracleComp spec Prop) :
    prEvent (mx >>= fun _ ↦ my) = prEvent my := by
  rw [prEvent_def, prEvent_def, evalDist_bind_const]

/-- Running `mx` and discarding its result gives a computation equal in distribution to the
continuation `my`. -/
theorem EvalDistEq.bind_const {β : Type} (mx : OracleComp spec α) (my : OracleComp spec β) :
    (mx >>= fun _ ↦ my) =ᵈ my :=
  _root_.EvalDistEq.of_forall_prEvent_eq fun p ↦ by
    rw [map_bind]
    exact prEvent_bind_const mx (p <$> my)

/-- Mapping an oracle computation to the constant `c` is equal in distribution to `pure c`. -/
theorem EvalDistEq.map_const {β : Type} (mx : OracleComp spec α) (c : β) :
    (fun _ ↦ c) <$> mx =ᵈ (pure c : OracleComp spec β) := by
  rw [map_eq_bind_pure_comp]
  exact EvalDistEq.bind_const mx (pure c)

/-- A property of every possible output holds almost surely. -/
theorem ae_evalDist_of_forall_mem_support [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (mx : OracleComp spec α) {p : α → Prop} (h : ∀ x ∈ support mx, p x) :
    ∀ᵐ x ∂𝒟[mx], p x := by
  rw [MeasureTheory.ae_iff, ← prEvent_eq_evalDist_of_discrete]
  exact prEvent_eq_zero_of_forall_mem_support mx _ fun x hx hn => hn (h x hx)

/-- An event containing every possible output has probability one. -/
theorem prEvent_eq_one_of_forall_mem_support (mx : OracleComp spec α) (p : α → Prop)
    (h : ∀ x ∈ support mx, p x) : Pr{let x ← mx}[p x] = 1 := by
  let : MeasurableSpace α := ⊤
  rw [prEvent_eq_evalDist_of_discrete, ← MeasureTheory.ae_iff_prob_eq_one Measurable.of_discrete]
  exact evalDist.ae_of_forall_mem_support mx p MeasurableSet.of_discrete h

/-- When `x` is the only reachable intermediate value that can lead to `y`, the point mass of a
bind at `y` factors as the point mass of the first draw at `x` times that of its continuation. -/
theorem prEvent_bind_eq_mul_of_unique {β : Type} (mx : OracleComp spec α)
    (my : α → OracleComp spec β) (x : α) (y : β)
    (h : ∀ x' ∈ support mx, y ∈ support (my x') → x' = x) :
    Pr{let z ← mx >>= my}[z = y] = Pr{let z ← mx}[z = x] * Pr{let z ← my x}[z = y] := by
  classical
  let : MeasurableSpace α := ⊤
  calc Pr{let z ← mx >>= my}[z = y]
      = ∫⁻ a, Pr{let z ← my a}[z = y] ∂𝒟[mx] := prEvent_bind_eq_lintegral_of_discrete mx my _
    _ = ∫⁻ a, ({x} : Set α).indicator (fun _ => Pr{let z ← my x}[z = y]) a ∂𝒟[mx] := by
        refine lintegral_congr_ae ((evalDist.ae_of_forall_mem_support mx (· ∈ support mx)
          MeasurableSet.of_discrete fun _ ha => ha).mono fun a ha => ?_)
        by_cases hax : a = x
        · subst hax
          simp
        · rw [Set.indicator_of_notMem (by simpa using hax)]
          exact prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hzy =>
            hax (h a ha (hzy ▸ hz))
    _ = Pr{let z ← my x}[z = y] * 𝒟[mx] {x} :=
        lintegral_indicator_const (measurableSet_singleton x) _
    _ = _ := by rw [← prEvent_eq_evalDist_singleton mx x, mul_comm]

/-- When all answer types are finite, computations that give each output the same probability
are equal in distribution. Both computations have finite support, which
`evalDist_eq_of_prEvent_eq_eq` requires. -/
theorem evalDistEq_of_forall_prEvent_eq_output [∀ t, Finite (spec.Range t)]
    {mx my : OracleComp spec α} (h : ∀ x, Pr{let y ← mx}[y = x] = Pr{let y ← my}[y = x]) :
    mx =ᵈ my :=
  evalDistEq_iff_evalDist_eq.mpr
    (evalDist_eq_of_prEvent_eq_eq mx my (support_finite mx) (support_finite my) h)

/-- When the answer measure of `t` is uniform (`OracleSpec.AnswerMeasure.IsUniformAt`), an event
of the lifted query has probability the fraction of answers that satisfy it. -/
theorem prEvent_liftM_query_eq_card_div (t : spec.Domain)
    [OracleSpec.AnswerMeasure.IsUniformAt spec t] [Fintype (spec.Range t)]
    (p : spec.Range t → Prop) [DecidablePred p] :
    Pr{let u ← (liftM (OracleSpec.query t) : OracleComp spec (spec.Range t))}[p u] =
      ((Finset.univ.filter p).card : ℝ≥0∞) / Fintype.card (spec.Range t) := by
  let : MeasurableSpace (spec.Range t) := ⊤
  rw [prEvent_eq_evalDist_of_discrete, evalDist_liftM_query_apply t MeasurableSet.of_discrete,
    OracleSpec.AnswerMeasure.IsUniformAt.toMeasure_eq_uniformOn, uniformOn_univ_apply_setOf]

/-- When the answer measure of `t` is uniform (`OracleSpec.AnswerMeasure.IsUniformAt`), an event
of `query t` has probability the fraction of answers that satisfy it. -/
theorem prEvent_query_eq_card_div (t : spec.Domain)
    [OracleSpec.AnswerMeasure.IsUniformAt spec t] [Fintype (spec.Range t)]
    (p : spec.Range t → Prop) [DecidablePred p] :
    Pr{let u ← (query t : OracleComp spec (spec.Range t))}[p u] =
      ((Finset.univ.filter p).card : ℝ≥0∞) / Fintype.card (spec.Range t) := by
  rw [HasQuery.instOfMonadLift_query]
  exact prEvent_liftM_query_eq_card_div t p

end measureSpec

open Classical in
/-- Suppose that the probability of `fire` plus `rate` times the probability of `¬ reach` is at
most `rate`, with probabilities under `𝒟[program]`. Then the probability of `fire` is at most
`rate` times the probability of `reach`. The hypothesis `hcredit` states the premise as the
expected value of `1` on outcomes where `fire` holds plus `rate` on outcomes where `reach`
fails. The rate must be finite. The conclusion follows because the probabilities of `reach` and
`¬ reach` sum to one: oracle computations never fail. -/
theorem prEvent_le_mul_prEvent_of_unreached_credit
    {ι : Type u} {spec : OracleSpec.{u, 0} ι}
    [OracleSpec.AnswerMeasure spec] {α : Type}
    (program : OracleComp spec α) (reach fire : α → Prop)
    (rate : ℝ≥0∞) (hfinite : rate ≠ ⊤)
    (hcredit : ∫⁻ value, value ∂𝒟[(fun outcome =>
      (if fire outcome then (1 : ℝ≥0∞) else 0) +
        (if ¬reach outcome then rate else 0)) <$> program] ≤ rate) :
    Pr{let outcome ← program}[fire outcome] ≤
      rate * Pr{let outcome ← program}[reach outcome] := by
  let _ : MeasurableSpace α := ⊤
  have eventIntegral (P : α → Prop) [DecidablePred P] (value : ℝ≥0∞) :
      ∫⁻ outcome, (if P outcome then value else 0) ∂𝒟[program] =
        value * Pr{let outcome ← program}[P outcome] := by
    have indicator_eq : (fun outcome => if P outcome then value else 0) =
        ({outcome | P outcome} : Set α).indicator (fun _ => value) := by
      funext outcome
      by_cases h : P outcome <;> simp [h]
    rw [indicator_eq, lintegral_indicator_const MeasurableSet.of_discrete,
      prEvent_eq_evalDist_of_discrete]
  rw [lintegral_id_evalDist_map,
    lintegral_add_left Measurable.of_discrete, eventIntegral fire 1] at hcredit
  have complementIntegral :
      (∫⁻ outcome, (if ¬reach outcome then rate else 0) ∂𝒟[program]) =
        rate * Pr{let outcome ← program}[¬reach outcome] := by
    simpa only using eventIntegral (fun outcome => ¬reach outcome) rate
  rw [complementIntegral, one_mul] at hcredit
  have partition : rate * Pr{let outcome ← program}[reach outcome] +
      rate * Pr{let outcome ← program}[¬reach outcome] = rate := by
    rw [← mul_add, prEvent_add_prEvent_not_eq_prEvent_true, prEvent_true_eq_one, mul_one]
  exact (ENNReal.add_le_add_iff_right
    (ENNReal.mul_ne_top hfinite (prEvent_ne_top _))).mp
      (hcredit.trans_eq partition.symm)

section uniformAnswerMeasure

variable {ι : Type u} {spec : OracleSpec.{u, 0} ι}
  [OracleSpec.UniformAnswerMeasure spec] {α : Type}

/-- Under uniform answer measures, an event has probability one exactly when it holds on every
possible output. -/
theorem prEvent_eq_one_iff (mx : OracleComp spec α) (p : α → Prop) :
    Pr{let x ← mx}[p x] = 1 ↔ ∀ x ∈ support mx, p x := by
  let : MeasurableSpace α := ⊤
  rw [prEvent_eq_evalDist_of_discrete]
  exact evalDist_apply_setOf_eq_one_iff_forall_mem_support mx p

/-- Under uniform answer measures, an event has probability zero exactly when it fails on every
possible output. -/
theorem prEvent_eq_zero_iff (mx : OracleComp spec α) (p : α → Prop) :
    Pr{let x ← mx}[p x] = 0 ↔ ∀ x ∈ support mx, ¬ p x := by
  let : MeasurableSpace α := ⊤
  refine ⟨fun h x hx hp ↦ ?_, prEvent_eq_zero_of_forall_mem_support mx p⟩
  rw [prEvent_eq_evalDist_of_discrete] at h
  have hpos : 0 < 𝒟[mx] {x} := (mem_support_iff_evalDist_singleton_pos mx x).mp hx
  have hle : 𝒟[mx] {x} ≤ 𝒟[mx] {y | p y} :=
    measure_mono (by rintro _ rfl; exact hp)
  rw [h] at hle
  exact absurd (le_antisymm hle bot_le) (ne_of_gt hpos)

/-- Under uniform answer measures, an event has positive probability exactly when some possible
output satisfies it. -/
theorem prEvent_pos_iff (mx : OracleComp spec α) (p : α → Prop) :
    0 < Pr{let x ← mx}[p x] ↔ ∃ x ∈ support mx, p x := by
  rw [pos_iff_ne_zero, ne_eq, prEvent_eq_zero_iff]
  push Not
  rfl

/-- Under uniform answer measures, an output is possible exactly when it has nonzero
probability. -/
theorem mem_support_iff_prEvent_ne_zero (mx : OracleComp spec α) (x : α) :
    x ∈ support mx ↔ Pr{let y ← mx}[y = x] ≠ 0 := by
  rw [ne_eq, prEvent_eq_zero_iff]
  simp

/-- Under uniform answer measures, a possible output has nonzero probability. -/
theorem prEvent_ne_zero_of_mem_support {mx : OracleComp spec α} {x : α} (hx : x ∈ support mx) :
    Pr{let y ← mx}[y = x] ≠ 0 :=
  (mem_support_iff_prEvent_ne_zero mx x).1 hx

/-- Under uniform answer measures, computations equal in distribution have the same possible
outputs. -/
theorem support_eq_of_evalDistEq {mx my : OracleComp spec α} (h : mx =ᵈ my) :
    support mx = support my := by
  let : MeasurableSpace α := ⊤
  ext x
  rw [mem_support_iff_evalDist_singleton_pos, mem_support_iff_evalDist_singleton_pos,
    h.evalDist_eq]

/-- **Union bound over a set of indices.** Under uniform answer measures, a uniform bound `ε` on
each event indexed by `T` bounds their union by `ε` times the cardinality of `T`, with no
finiteness hypothesis: an infinite `T` makes the bound trivial unless `ε = 0`, and then no
possible output satisfies any of the events. -/
theorem prEvent_exists_mem_le_encard_mul {κ : Type} (mx : OracleComp spec α) (T : Set κ)
    (p : κ → α → Prop) {ε : ℝ≥0∞} (h : ∀ i ∈ T, Pr{let x ← mx}[p i x] ≤ ε) :
    Pr{let x ← mx}[∃ i ∈ T, p i x] ≤ ε * (T.encard : ℝ≥0∞) := by
  by_cases hfin : T.Finite
  · calc Pr{let x ← mx}[∃ i ∈ T, p i x]
        = Pr{let x ← mx}[∃ i ∈ hfin.toFinset, p i x] := by simp only [Set.Finite.mem_toFinset]
      _ ≤ ∑ i ∈ hfin.toFinset, Pr{let x ← mx}[p i x] := prEvent_exists_finset_le _ _ _
      _ ≤ hfin.toFinset.card • ε :=
          Finset.sum_le_card_nsmul _ _ _ fun i hi ↦ h i (hfin.mem_toFinset.1 hi)
      _ = ε * (T.encard : ℝ≥0∞) := by
          rw [nsmul_eq_mul, mul_comm, hfin.encard_eq_coe_toFinset_card]
          simp only [ENat.toENNReal_coe]
  rcases eq_or_ne ε 0 with rfl | hε₀
  · refine ((prEvent_eq_zero_iff mx _).2 fun x hx ⟨i, hi, hp⟩ ↦ ?_).trans_le zero_le
    exact ((prEvent_pos_iff mx (p i)).2 ⟨x, hx, hp⟩).ne' (nonpos_iff_eq_zero.1 (h i hi))
  · rw [Set.Infinite.encard_eq hfin, ENat.toENNReal_top, ENNReal.mul_top hε₀]
    exact le_top

/-- A wrapped optional oracle computation has a probability-one event exactly when every
possible output is a present value satisfying the event. -/
theorem OptionT.prEvent_mk_eq_one_iff (mx : OracleComp spec (Option α)) (p : α → Prop) :
    Pr{let x ← OptionT.mk mx}[p x] = 1 ↔ ∀ o ∈ support mx, ∃ x, o = some x ∧ p x := by
  rw [OptionT.prEvent_mk, prEvent_eq_one_iff]
  refine forall₂_congr fun o _ ↦ ?_
  cases o <;> simp

/-- A wrapped optional oracle computation has a probability-zero event exactly when no
possible present value satisfies the event. -/
theorem OptionT.prEvent_mk_eq_zero_iff (mx : OracleComp spec (Option α)) (p : α → Prop) :
    Pr{let x ← OptionT.mk mx}[p x] = 0 ↔ ∀ x, some x ∈ support mx → ¬ p x := by
  rw [OptionT.prEvent_mk, prEvent_eq_zero_iff]
  constructor
  · intro h x hx
    simpa using h (some x) hx
  · intro h o ho
    cases o with
    | none => simp
    | some x => simpa using h x ho

/-- A wrapped optional oracle computation has a positive-probability event exactly when some
possible present value satisfies the event. -/
theorem OptionT.prEvent_mk_pos_iff (mx : OracleComp spec (Option α)) (p : α → Prop) :
    0 < Pr{let x ← OptionT.mk mx}[p x] ↔ ∃ x, some x ∈ support mx ∧ p x := by
  rw [pos_iff_ne_zero, ne_eq, OptionT.prEvent_mk_eq_zero_iff]
  push Not
  rfl

/-- A wrapped optional oracle computation is lossless exactly when `none` is unreachable. -/
theorem OptionT.isProbabilityMeasure_mk_iff (mx : OracleComp spec (Option α))
    [MeasurableSpace α] [DiscreteMeasurableSpace α] :
    IsProbabilityMeasure 𝒟[OptionT.mk mx] ↔ none ∉ support mx := by
  rw [isProbabilityMeasure_iff, OptionT.evalDist_apply_univ, OptionT.run_mk]
  rw [show ({value | value.isSome} : Set (Option α)) = {value | value ≠ none} by
    ext o; cases o <;> simp]
  rw [evalDist_apply_setOf_eq_one_iff_forall_mem_support]
  constructor
  · intro h hnone
    exact h none hnone rfl
  · intro h o ho
    rintro rfl
    exact h ho

/-- Let `sample` be a computation in a monad `m` with lawful measure semantics whose output
measure is uniform on `spec.Range t`. If `g u` and `f u` have the same output measure for every
answer `u`, then `sample >>= g` has the same output measure as `query t >>= f`, where the query
is answered uniformly by `OracleSpec.UniformAnswerMeasure spec`. -/
theorem evalDist_bind_eq_query_bind_of_uniform {m : Type → Type v} [Monad m]
    [EvalDistSemantics m] [LawfulEvalDistSemantics m] {β : Type} [MeasurableSpace β]
    (t : spec.Domain) {_ : MeasurableSpace (spec.Range t)} [DiscreteMeasurableSpace (spec.Range t)]
    (sample : m (spec.Range t)) (hsample : 𝒟[sample] = uniformOn Set.univ)
    (g : spec.Range t → m β) (f : spec.Range t → OracleComp spec β)
    (h : ∀ u, 𝒟[g u] = 𝒟[f u]) :
    𝒟[sample >>= g] =
      𝒟[(liftM (OracleSpec.query t) : OracleComp spec (spec.Range t)) >>= f] := by
  rw [evalDist_bind_of_discrete, evalDist_bind_of_discrete, hsample,
    evalDist_liftM_query_uniform]
  simp_rw [h]

end uniformAnswerMeasure

/-! ## Event masses under different measurable structures -/

/-- The mass of an event does not depend on the measurable structure that makes it measurable:
it is the mass under the discrete structure `⊤`. Statements proved at `⊤` therefore apply under
any chosen measurable space on the output, such as a Borel structure. -/
theorem evalDist_apply_eq_top_apply
    {ι : Type u} {α : Type} {spec : OracleSpec.{u, 0} ι}
    [OracleSpec.AnswerMeasure spec]
    [MeasurableSpace α] (mx : OracleComp spec α) {s : Set α} (hs : MeasurableSet s) :
    𝒟[mx] s = (letI : MeasurableSpace α := ⊤; 𝒟[mx]) s := by
  induction mx using OracleComp.inductionOn with
  | pure a =>
    rw [evalDist_pure, Measure.dirac_apply' a hs]
    let : MeasurableSpace α := ⊤
    rw [evalDist_pure, Measure.dirac_apply' a MeasurableSpace.measurableSet_top]
  | query_bind t k ih =>
    let : MeasurableSpace (spec.Range t) := ⊤
    rw [evalDist_bind_of_discrete, Measure.bind_apply hs Measurable.of_discrete.aemeasurable]
    let : MeasurableSpace α := ⊤
    rw [evalDist_bind_of_discrete, Measure.bind_apply MeasurableSpace.measurableSet_top
      Measurable.of_discrete.aemeasurable]
    exact lintegral_congr fun u ↦ ih u

end OracleComp
