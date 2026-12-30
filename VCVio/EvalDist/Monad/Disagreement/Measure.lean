/-
Copyright (c) 2026 Oleksandr Vovkotrub. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oleksandr Vovkotrub, Devon Tuma
-/

module
public import ToMathlib.Probability.Kernel.Bounds
public import VCVio.EvalDist.Monad.Measure
public import VCVio.EvalDist.ProbabilityNotation
public import VCVio.EvalDist.Monad.Branch

/-!
# Event bounds after a common prefix

This file compares event probabilities of `mx >>= f` with those of `mx >>= g i` for finitely many
reference continuations `g i : α → m Prop`. Suppose that for each output `a` of the prefix `mx`,
the probability of an event `p` under `f a` is at most the sum over `i` of the probability that
`g i a` returns `True`, plus an allowance. Then the same holds after the prefix, with the allowance
integrated under `𝒟[mx]`. Two forms are given. In the first the
hypothesis holds for almost every `a` under `𝒟[mx]`, for a given measurable space on `α`. In the
second it holds for every `a ∈ support mx`, and the statement needs no measurable space on `α`. A
constant allowance `ε` is then multiplied by the probability that `mx` succeeds.

The disagreement bounds are the case of a game hop that changes the continuation from `oc` to
`my`. Where a disagreement event `D` of the prefix does not hold, the event under `my x` is at
most the event under `oc x` plus `ε`. The bound after the prefix then adds the probability of
`D` (`prEvent_bind_le_add_of_disagree`). Alternatively it adds the probability of a bad flag `r`
raised by a third continuation `ob`, when `ob x` raises `r` with probability one wherever `D x`
holds (`prEvent_bind_le_add_bad_of_disagree`). `prEvent_bind_le_add_bad_disagree` adds both
probabilities and needs no link between `D` and `r`.

## Main statements

* `prEvent_bind_le_sum_add_lintegral_ae`: the almost-everywhere form, with the allowance
  integrated under `𝒟[mx]`.
* `prEvent_bind_le_sum_add_of_support`: the form with hypotheses on `support mx` and a constant
  allowance.
* `prEvent_bind_le_add_bad_disagree`: the probabilities of `D` and of the bad flag are both charged.
  The two bounds below are special cases.
* `prEvent_bind_le_add_of_disagree`: the probability of `D` is charged.
* `prEvent_bind_le_add_bad_of_disagree`: the probability of the bad flag is charged.
* `absDiff_prEvent_bind_le_add_of_disagree`, `absDiff_prEvent_bind_le`: the two-sided forms, for
  the distance `ENNReal.absDiff` between the probabilities of `q` after the two continuations.
-/

public section

open MeasureTheory
open scoped ENNReal

universe v
variable {m : Type → Type v} [Monad m] [LawfulMonad m]
  [EvalDistSemantics m] [LawfulEvalDistSemantics m]
  {α β ι : Type}

/-- If, for almost every `a` under `𝒟[mx]`, the probability of `p` under `f a` is at most the sum
over `i` of the probability that `g i a` returns `True` plus `bound a`, then the same holds after
the prefix `mx`, with `bound` integrated under `𝒟[mx]`. The families `a ↦ 𝒟[p <$> f a]` and
`a ↦ 𝒟[g i a]` must be measurable. The function `bound` need not be measurable. -/
theorem prEvent_bind_le_sum_add_lintegral_ae [Fintype ι] [MeasurableSpace α]
    (mx : m α) (f : α → m β) (p : β → Prop)
    (g : ι → α → m Prop)
    (hf : Measurable fun a ↦ 𝒟[p <$> f a])
    (hg : ∀ i, Measurable fun a ↦ 𝒟[g i a]) (bound : α → ENNReal)
    (h : ∀ᵐ a ∂𝒟[mx], Pr{let b ← f a}[p b] ≤
      (∑ i, Pr{let q ← g i a}[q]) + bound a) :
    Pr{let b ← mx >>= f}[p b] ≤
      (∑ i, Pr{let q ← mx >>= g i}[q]) + ∫⁻ a, bound a ∂𝒟[mx] := by
  have hg' (i : ι) : Measurable fun a ↦ Pr{let q ← g i a}[q] := by
    simp only [prEvent_def]
    exact (Measure.measurable_coe (measurableSet_singleton True)).comp (hg i)
  rw [prEvent_bind_eq_lintegral mx f p hf]
  simp_rw [prEvent_bind mx _ (hg _)]
  exact lintegral_le_sum_add_lintegral_of_le_ae Finset.univ
    (fun i _ ↦ (hg' i).aemeasurable) h

/-- The form of `prEvent_bind_le_sum_add_lintegral_ae` with hypotheses for every `a ∈ support mx`
and a constant allowance `ε`. After the prefix the allowance is `ε` times the probability that
`mx` succeeds. The statement needs no measurable space on `α`: the proof equips `α` with the
coarsest σ-algebra that makes `a ↦ 𝒟[p <$> f a]` and each `a ↦ 𝒟[g i a]` measurable. -/
theorem prEvent_bind_le_sum_add_mul_mass_of_support [Fintype ι] [MonadAttach m]
    [WeaklyLawfulMonadAttach m]
    (mx : m α) (f : α → m β) (p : β → Prop) (g : ι → α → m Prop) (ε : ENNReal)
    (h : ∀ a ∈ support mx, Pr{let b ← f a}[p b] ≤
      (∑ i, Pr{let q ← g i a}[q]) + ε) :
    Pr{let b ← mx >>= f}[p b] ≤ (∑ i, Pr{let q ← mx >>= g i}[q]) +
      ε * Pr{let _a ← mx}[True] := by
  let obs : α → Measure Prop × (ι → Measure Prop) := fun a ↦ (𝒟[p <$> f a], fun i ↦ 𝒟[g i a])
  let : MeasurableSpace α := MeasurableSpace.comap obs inferInstance
  have hobs : Measurable obs := comap_measurable obs
  have hf : Measurable fun a ↦ 𝒟[p <$> f a] := measurable_fst.comp hobs
  have hg (i : ι) : Measurable fun a ↦ 𝒟[g i a] :=
    (measurable_pi_apply i).comp (measurable_snd.comp hobs)
  have hp : Measurable fun a ↦ Pr{let b ← f a}[p b] := by
    simp only [prEvent_def]
    exact (Measure.measurable_coe (measurableSet_singleton True)).comp hf
  have hq (i : ι) : Measurable fun a ↦ Pr{let q ← g i a}[q] := by
    simp only [prEvent_def]
    exact (Measure.measurable_coe (measurableSet_singleton True)).comp (hg i)
  have hae := evalDist.ae_of_forall_mem_support mx _
    (measurableSet_le hp ((Finset.measurable_sum _ fun i _ ↦ hq i).add_const ε)) h
  have hb := prEvent_bind_le_sum_add_lintegral_ae mx f p g hf hg (fun _ ↦ ε) hae
  simpa only [lintegral_const, prEvent_eq_evalDist mx (fun _ ↦ True) measurable_const,
    Set.ofPred_true] using hb

/-- If `Success` has probability at most `error b` under `suffix b` for almost every
non-exceptional output `b` of `mx`, then after the prefix `Success` has probability at most that of
`Exceptional` plus the integral of `error` over the non-exceptional outputs. The statement uses
the discrete σ-algebra on `α`. The integral is with respect to `𝒟[mx]` and is not normalized:
neither computation has to succeed with probability one. -/
theorem prEvent_bind_le_prEvent_add_lintegral_ae
    (mx : m α) (suffix : α → m β) (Exceptional : α → Prop) (Success : β → Prop)
    (error : α → ENNReal)
    (hsuffix : letI : MeasurableSpace α := ⊤
      ∀ᵐ b ∂𝒟[mx], ¬ Exceptional b → Pr{let value ← suffix b}[Success value] ≤ error b) :
    let : MeasurableSpace α := ⊤
    Pr{let value ← mx >>= suffix}[Success value] ≤
      Pr{let b ← mx}[Exceptional b] +
        ∫⁻ b in {b | ¬ Exceptional b}, error b ∂𝒟[mx] := by
  let : MeasurableSpace α := ⊤
  have h := prEvent_bind_le_sum_add_lintegral_ae mx suffix Success
    (fun _ : Unit => fun b => pure (Exceptional b)) Measurable.of_discrete
    (fun _ => Measurable.of_discrete) ({b | ¬ Exceptional b}.indicator error) <|
      hsuffix.mono fun b hb => by by_cases he : Exceptional b <;> simp_all
  simpa only [Fintype.sum_unique, bind_assoc, pure_bind, bind_pure_comp,
    lintegral_indicator MeasurableSet.of_discrete] using h

/-- If, for every `a ∈ support mx`, the probability of `p` under `f a` is at most the sum over `i`
of the probability that `g i a` returns `True` plus `ε`, then the same holds after the prefix
`mx`. -/
theorem prEvent_bind_le_sum_add_of_support [Fintype ι] [MonadAttach m]
    [WeaklyLawfulMonadAttach m]
    (mx : m α) (f : α → m β) (p : β → Prop) (g : ι → α → m Prop) (ε : ENNReal)
    (h : ∀ a ∈ support mx, Pr{let b ← f a}[p b] ≤
      (∑ i, Pr{let q ← g i a}[q]) + ε) :
    Pr{let b ← mx >>= f}[p b] ≤ (∑ i, Pr{let q ← mx >>= g i}[q]) + ε :=
  (prEvent_bind_le_sum_add_mul_mass_of_support mx f p g ε h).trans <|
    add_le_add le_rfl ((mul_le_mul' le_rfl (prEvent_le_one _)).trans_eq (mul_one ε))

variable {γ : Type} [MonadAttach m] [WeaklyLawfulMonadAttach m]

/-- **Disagreement event and bad flag.** The general bound with both charges: the probability of
`D` under `mx`, at most `ε₁`, and the probability of the bad flag `r` after `mx >>= ob`, which may
appear in the hypothesis off `D`. -/
theorem prEvent_bind_le_add_bad_disagree {mx : m α}
    {my oc : α → m β} {ob : α → m γ}
    {q : β → Prop} {r : γ → Prop} {D : α → Prop} {ε₁ ε₂ : ENNReal}
    (hD : Pr{let x ← mx}[D x] ≤ ε₁)
    (h : ∀ x ∈ support mx, ¬D x → Pr{let y ← my x}[q y] ≤
      Pr{let y ← oc x}[q y] + Pr{let z ← ob x}[r z] + ε₂) :
    Pr{let y ← mx >>= my}[q y] ≤ Pr{let y ← mx >>= oc}[q y] +
      Pr{let z ← mx >>= ob}[r z] + ε₁ + ε₂ := by
  have hb := prEvent_bind_le_sum_add_of_support mx my q
    ![fun x ↦ q <$> oc x, fun x ↦ r <$> ob x, fun x ↦ pure (D x)] ε₂ fun x hx ↦ by
      rw [Fin.sum_univ_three]
      by_cases hDx : D x
      · exact (prEvent_le_one _).trans <| le_add_right <| le_add_left (by simp [hDx])
      · simpa [hDx] using h x hx hDx
  simp only [Fin.sum_univ_three, Matrix.cons_val, bind_pure_comp, ← map_bind] at hb
  exact hb.trans (by gcongr)

/-- **Disagreement event.** Suppose the event `D` has probability at most `ε₁` under `mx`, and for
every `x ∈ support mx` where `D x` fails, `q` is at most as likely under `my x` as under `oc x` plus
`ε₂`. Then `q` is at most as likely after `mx >>= my` as after `mx >>= oc`, plus `ε₁ + ε₂`. -/
theorem prEvent_bind_le_add_of_disagree {mx : m α} {my oc : α → m β}
    {q : β → Prop} {D : α → Prop} {ε₁ ε₂ : ENNReal}
    (hD : Pr{let x ← mx}[D x] ≤ ε₁)
    (h : ∀ x ∈ support mx, ¬D x →
      Pr{let y ← my x}[q y] ≤ Pr{let y ← oc x}[q y] + ε₂) :
    Pr{let y ← mx >>= my}[q y] ≤ Pr{let y ← mx >>= oc}[q y] + ε₁ + ε₂ := by
  simpa using prEvent_bind_le_add_bad_disagree (ob := fun _ ↦ pure ()) (r := fun _ ↦ False) hD
    (by simpa using h)

/-- **Disagreement event, two-sided.** Suppose the event `D` has probability at most `ε₁` under
`mx`, and for every `x ∈ support mx` where `D x` fails, the probabilities of `q` under `my x` and
under `oc x` differ by at most `ε₂`. Then the probabilities of `q` after `mx >>= my` and after
`mx >>= oc` differ by at most `ε₁ + ε₂`. -/
theorem absDiff_prEvent_bind_le_add_of_disagree {mx : m α} {my oc : α → m β}
    {q : β → Prop} {D : α → Prop} {ε₁ ε₂ : ENNReal}
    (hD : Pr{let x ← mx}[D x] ≤ ε₁)
    (h : ∀ x ∈ support mx, ¬D x →
      ENNReal.absDiff (Pr{let y ← my x}[q y]) (Pr{let y ← oc x}[q y]) ≤ ε₂) :
    ENNReal.absDiff (Pr{let y ← mx >>= my}[q y]) (Pr{let y ← mx >>= oc}[q y]) ≤ ε₁ + ε₂ :=
  ENNReal.absDiff_le_iff.2
    ⟨(prEvent_bind_le_add_of_disagree hD fun x hx hDx ↦
        (ENNReal.absDiff_le_iff.1 (h x hx hDx)).1).trans_eq (add_assoc _ _ _),
      (prEvent_bind_le_add_of_disagree hD fun x hx hDx ↦
        (ENNReal.absDiff_le_iff.1 (h x hx hDx)).2).trans_eq (add_assoc _ _ _)⟩

/-- **Common prefix, two-sided.** If for every `x ∈ support mx` the probabilities of `q` under
`my x` and under `oc x` differ by at most `ε`, then the probabilities of `q` after `mx >>= my` and
after `mx >>= oc` differ by at most `ε`. -/
theorem absDiff_prEvent_bind_le {mx : m α} {my oc : α → m β} {q : β → Prop} {ε : ENNReal}
    (h : ∀ x ∈ support mx,
      ENNReal.absDiff (Pr{let y ← my x}[q y]) (Pr{let y ← oc x}[q y]) ≤ ε) :
    ENNReal.absDiff (Pr{let y ← mx >>= my}[q y]) (Pr{let y ← mx >>= oc}[q y]) ≤ ε :=
  (absDiff_prEvent_bind_le_add_of_disagree (D := fun _ ↦ False) (ε₁ := 0) (by simp)
    fun x hx _ ↦ h x hx).trans_eq (zero_add ε)

/-- **Bad flag raised on disagreement.** Suppose that for every `x ∈ support mx`, the bad flag `r`
is raised with probability one under `ob x` when `D x` holds, and otherwise `q` under `my x` is at
most `q` under `oc x` plus `r` under `ob x` plus `ε`. Then the probability of `q` after
`mx >>= my` is at most that after `mx >>= oc`, plus the probability of `r` after `mx >>= ob`, plus
`ε`. -/
theorem prEvent_bind_le_add_bad_of_disagree' {mx : m α}
    {my oc : α → m β} {ob : α → m γ}
    {q : β → Prop} {r : γ → Prop} {D : α → Prop} {ε : ENNReal}
    (hbad : ∀ x ∈ support mx, D x → Pr{let z ← ob x}[r z] = 1)
    (h : ∀ x ∈ support mx, ¬D x → Pr{let y ← my x}[q y] ≤
      Pr{let y ← oc x}[q y] + Pr{let z ← ob x}[r z] + ε) :
    Pr{let y ← mx >>= my}[q y] ≤
      Pr{let y ← mx >>= oc}[q y] + Pr{let z ← mx >>= ob}[r z] + ε := by
  simpa using prEvent_bind_le_add_bad_disagree (mx := mx) (D := fun _ ↦ False) (ε₁ := 0) (by simp)
    fun x hx _ ↦ by
      by_cases hDx : D x
      · exact (prEvent_le_one _).trans <| le_add_right <| le_add_left (hbad x hx hDx).ge
      · exact h x hx hDx

/-- **Bad flag raised on disagreement.** The form of `prEvent_bind_le_add_bad_of_disagree'`
whose hypothesis off `D` does not mention the bad flag: `q` under `my x` is at most `q` under
`oc x` plus `ε`. The bound after the prefix still charges the probability of `r` after
`mx >>= ob`. -/
theorem prEvent_bind_le_add_bad_of_disagree {mx : m α}
    {my oc : α → m β} {ob : α → m γ}
    {q : β → Prop} {r : γ → Prop} {D : α → Prop} {ε : ENNReal}
    (hbad : ∀ x ∈ support mx, D x → Pr{let z ← ob x}[r z] = 1)
    (h : ∀ x ∈ support mx, ¬D x →
      Pr{let y ← my x}[q y] ≤ Pr{let y ← oc x}[q y] + ε) :
    Pr{let y ← mx >>= my}[q y] ≤
      Pr{let y ← mx >>= oc}[q y] + Pr{let z ← mx >>= ob}[r z] + ε :=
  prEvent_bind_le_add_bad_of_disagree' hbad fun x hx hDx ↦
    (h x hx hDx).trans (add_le_add (le_add_right le_rfl) le_rfl)
