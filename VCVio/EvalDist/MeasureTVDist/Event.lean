/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.EvalDist.MeasureTVDist.Basic
public import VCVio.EvalDist.ProbabilityBounds

/-!
# Total variation, events and bad events

This file relates the total variation distance `measureETVDist` (in `ℝ≥0∞`) and its real value
`measureTVDist`, defined in `VCVio/EvalDist/MeasureTVDist/Basic.lean`, to event probabilities
`Pr{…}[…]`. The probability of a measurable event under one computation is at most its
probability under the other plus the distance. Applying the same measurable function to the
outputs of both computations does not increase the distance.

The file also bounds the distance by the probability of a bad event. Suppose every event has the
same probability under `mx` and `my` when restricted to outputs that are not bad, and the bad
event is no more likely under `my` than under `mx`. Then the distance between `f <$> mx` and
`f <$> my` is at most the probability of the bad event under `mx`, for every `f`. This statement
reads events through `Pr{…}[…]`: it needs no measurable space on the output type of `mx`, only on
the type of `f`'s results.

## Main statements

* `prEvent_le_prEvent_add_measureETVDist`: a measurable event is at most as likely under `mx` as
  under `my` plus `measureETVDist mx my`.
* `abs_prEvent_toReal_sub_le_measureTVDist`: the same bound for the real absolute difference.
* `measureETVDist_map_le`: post-processing by a measurable function does not increase the
  distance.
* `measureETVDist_map_le_prEvent_of_agree`: computations that agree off a bad event are within
  its probability, after any post-processing.
* `measureETVDist_map_le_map_add_prEvent_bad`: post-processing with two different functions that
  agree through a public view, outside a bad event.
-/

public section

open MeasureTheory
open scoped ENNReal

universe v

variable {m : Type → Type v} [Monad m] [LawfulMonad m] [EvalDistSemantics m]
  [LawfulEvalDistSemantics m] {α β : Type}

/-- The probability of a measurable event `p` under `mx` is at most its probability under `my`
plus the total variation distance `measureETVDist mx my`. -/
theorem prEvent_le_prEvent_add_measureETVDist [MeasurableSpace α] (mx my : m α) (p : α → Prop)
    (hp : Measurable p) :
    Pr{let x ← mx}[p x] ≤ Pr{let y ← my}[p y] + measureETVDist mx my := by
  rw [prEvent_eq_evalDist mx p hp, prEvent_eq_evalDist my p hp]
  exact (ENNReal.absDiff_le_iff.1
    (measure_absDiff_apply_le_measureETVDist mx my (measurableSet_setOfPred.2 hp))).1

/-- Applying the same measurable function `f` to the outputs of `mx` and `my` does not increase
their total variation distance. -/
theorem measureETVDist_map_le [MeasurableSpace α] [MeasurableSpace β] (mx my : m α) (f : α → β)
    (hf : Measurable f) : measureETVDist (f <$> mx) (f <$> my) ≤ measureETVDist mx my := by
  simp only [measureETVDist, evalDist_map mx hf, evalDist_map my hf]
  exact Measure.statEDist_map_le _ _ f hf

/-- Measurable post-processing of both computations cannot increase real total variation. -/
theorem measureTVDist_map_le [MeasurableSpace α] [MeasurableSpace β] (mx my : m α) (f : α → β)
    (hf : Measurable f) : measureTVDist (f <$> mx) (f <$> my) ≤ measureTVDist mx my := by
  rw [measureTVDist_eq_toReal_measureETVDist, measureTVDist_eq_toReal_measureETVDist]
  exact ENNReal.toReal_mono (measureETVDist_ne_top mx my) (measureETVDist_map_le mx my f hf)

/-- The real probabilities of a measurable event under two computations differ by at most their
real total variation. -/
theorem abs_prEvent_toReal_sub_le_measureTVDist [MeasurableSpace α] (mx my : m α)
    (p : α → Prop) (hp : Measurable p) :
    |(Pr{let x ← mx}[p x]).toReal - (Pr{let y ← my}[p y]).toReal| ≤ measureTVDist mx my := by
  have hfin (mz : m α) : (Pr{let x ← mz}[p x]) + measureETVDist mx my ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨prEvent_ne_top _, measureETVDist_ne_top mx my⟩
  have h₁ := ENNReal.toReal_mono (hfin my) (prEvent_le_prEvent_add_measureETVDist mx my p hp)
  have h₂ := ENNReal.toReal_mono (hfin mx)
    (measureETVDist_comm my mx ▸ prEvent_le_prEvent_add_measureETVDist my mx p hp)
  rw [ENNReal.toReal_add (prEvent_ne_top _) (measureETVDist_ne_top mx my)] at h₁ h₂
  rw [measureTVDist_eq_toReal_measureETVDist, abs_sub_le_iff]
  exact ⟨by linarith, by linarith⟩

/-- **Agreement off a bad event.** Suppose that for every event `p`, the probability of
`p x ∧ ¬bad x` is the same under `mx` and `my`, and that `bad` is at most as likely under `my` as
under `mx`. Then for every `f`, the distance between `f <$> mx` and `f <$> my` is at most the
probability of `bad` under `mx`. The type `α` of outputs needs no measurable space. -/
theorem measureETVDist_map_le_prEvent_of_agree [MeasurableSpace β] (mx my : m α) (f : α → β)
    (bad : α → Prop)
    (hagree : ∀ p : α → Prop,
      Pr{let x ← mx}[p x ∧ ¬bad x] = Pr{let y ← my}[p y ∧ ¬bad y])
    (hbad : Pr{let y ← my}[bad y] ≤ Pr{let x ← mx}[bad x]) :
    measureETVDist (f <$> mx) (f <$> my) ≤ Pr{let x ← mx}[bad x] := by
  refine iSup_le fun A => ?_
  have hsplit (mz : m α) : 𝒟[f <$> mz] A.val =
      Pr{let x ← mz}[f x ∈ A.val ∧ bad x] + Pr{let x ← mz}[f x ∈ A.val ∧ ¬bad x] := by
    have h := prEvent_eq_evalDist (f <$> mz) (· ∈ A.val) A.property.mem
    rw [Set.ofPred_mem_eq] at h
    rw [← h, prEvent_map, prEvent_eq_prEvent_and_add_prEvent_and_not _ _ bad]
  rw [hsplit mx, hsplit my, hagree fun x => f x ∈ A.val]
  have h₁ : Pr{let x ← mx}[f x ∈ A.val ∧ bad x] ≤ Pr{let x ← mx}[bad x] :=
    prEvent_mono mx _ _ fun _ hx => hx.2
  have h₂ : Pr{let y ← my}[f y ∈ A.val ∧ bad y] ≤ Pr{let x ← mx}[bad x] :=
    (prEvent_mono my _ _ fun _ hy => hy.2).trans hbad
  refine ENNReal.absDiff_le_iff.2 ⟨?_, ?_⟩
  · calc _ ≤ Pr{let x ← mx}[bad x] + Pr{let y ← my}[f y ∈ A.val ∧ ¬bad y] := add_le_add h₁ le_rfl
      _ ≤ _ := by rw [add_comm]; exact add_le_add le_add_self le_rfl
  · calc _ ≤ Pr{let x ← mx}[bad x] + Pr{let y ← my}[f y ∈ A.val ∧ ¬bad y] := add_le_add h₂ le_rfl
      _ ≤ _ := by rw [add_comm]; exact add_le_add le_add_self le_rfl

/-- **Post-processing through a public view.** Let `pub : α → β` map each output of `oa` to a
value of the output type of `ob`, and suppose `fa a = fb (pub a)` whenever `pub a` is not bad.
Then the distance between `fa <$> oa` and `fb <$> ob` is at most the distance between
`pub <$> oa` and `ob` plus the probability of `bad` under `ob`. The types `α` and `β` carry
discrete measurable spaces. -/
theorem measureETVDist_map_le_map_add_prEvent_bad {γ : Type}
    [MeasurableSpace α] [DiscreteMeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace β]
    [MeasurableSpace γ]
    (oa : m α) (ob : m β) (pub : α → β) (fa : α → γ) (fb : β → γ) (bad : β → Prop)
    (h_eq : ∀ a b, pub a = b → ¬ bad b → fa a = fb b) :
    measureETVDist (fa <$> oa) (fb <$> ob) ≤
      measureETVDist (pub <$> oa) ob + Pr{let y ← ob}[bad y] := by
  refine iSup_le fun A => ?_
  set T := measureETVDist (pub <$> oa) ob
  let Bd : Set β := {b | bad b}
  let G : Set β := {b | ¬ bad b ∧ fb b ∈ A.val}
  have hT (S : Set β) : ENNReal.absDiff (𝒟[pub <$> oa] S) (𝒟[ob] S) ≤ T :=
    measure_absDiff_apply_le_measureETVDist _ _ MeasurableSet.of_discrete
  have hbad : Pr{let y ← ob}[bad y] = 𝒟[ob] Bd := prEvent_eq_evalDist_of_discrete ob bad
  have hfa : 𝒟[fa <$> oa] A.val = 𝒟[oa] (fa ⁻¹' A.val) := by
    rw [evalDist_map oa Measurable.of_discrete, Measure.map_apply Measurable.of_discrete A.property]
  have hfb : 𝒟[fb <$> ob] A.val = 𝒟[ob] (fb ⁻¹' A.val) := by
    rw [evalDist_map ob Measurable.of_discrete, Measure.map_apply Measurable.of_discrete A.property]
  have hpub (S : Set β) : 𝒟[pub <$> oa] S = 𝒟[oa] (pub ⁻¹' S) := by
    rw [evalDist_map oa Measurable.of_discrete,
      Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
  -- The first run's mass of `A` is squeezed between the public masses of `G` and `G ∪ Bd`.
  have hlo : 𝒟[pub <$> oa] G ≤ 𝒟[fa <$> oa] A.val := by
    rw [hpub, hfa]
    exact measure_mono fun a ha => show fa a ∈ A.val from (h_eq a (pub a) rfl ha.1) ▸ ha.2
  have hhi : 𝒟[fa <$> oa] A.val ≤ 𝒟[pub <$> oa] (G ∪ Bd) := by
    rw [hpub, hfa]
    refine measure_mono fun a ha => ?_
    by_cases hb : bad (pub a)
    · exact Or.inr hb
    · exact Or.inl ⟨hb, show fb (pub a) ∈ A.val from (h_eq a (pub a) rfl hb) ▸ ha⟩
  -- The second run's mass of `A` is squeezed between its masses of `G` and `G ∪ Bd`.
  have hlo' : 𝒟[ob] G ≤ 𝒟[fb <$> ob] A.val := by
    rw [hfb]
    exact measure_mono fun b hb => hb.2
  have hhi' : 𝒟[fb <$> ob] A.val ≤ 𝒟[ob] G + 𝒟[ob] Bd := by
    rw [hfb]
    refine (measure_mono fun b hb => ?_).trans (measure_union_le G Bd)
    by_cases hbb : bad b
    · exact Or.inr hbb
    · exact Or.inl ⟨hbb, hb⟩
  rw [hbad]
  refine ENNReal.absDiff_le_iff.2 ⟨?_, ?_⟩
  · calc 𝒟[fa <$> oa] A.val ≤ 𝒟[pub <$> oa] (G ∪ Bd) := hhi
      _ ≤ 𝒟[ob] (G ∪ Bd) + T := (ENNReal.absDiff_le_iff.1 (hT _)).1
      _ ≤ (𝒟[ob] G + 𝒟[ob] Bd) + T := add_le_add (measure_union_le G Bd) le_rfl
      _ ≤ (𝒟[fb <$> ob] A.val + 𝒟[ob] Bd) + T := add_le_add (add_le_add hlo' le_rfl) le_rfl
      _ = 𝒟[fb <$> ob] A.val + (T + 𝒟[ob] Bd) := by ring
  · calc 𝒟[fb <$> ob] A.val ≤ 𝒟[ob] G + 𝒟[ob] Bd := hhi'
      _ ≤ (𝒟[pub <$> oa] G + T) + 𝒟[ob] Bd :=
        add_le_add (ENNReal.absDiff_le_iff.1 (hT _)).2 le_rfl
      _ ≤ (𝒟[fa <$> oa] A.val + T) + 𝒟[ob] Bd := add_le_add (add_le_add hlo le_rfl) le_rfl
      _ = 𝒟[fa <$> oa] A.val + (T + 𝒟[ob] Bd) := by ring
