/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
public import PolyFun.Control.Monad.Measure.Lossless
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import VCVio.EvalDist.Defs.Measure.Core
public import VCVio.EvalDist.Monad.Measure
public import VCVio.OracleComp.Constructions.WithoutReplacement.Basic

/-!
# Exchangeability of drawing without replacement

`VCVio.OracleComp.Constructions.WithoutReplacement.Basic` gives the loop and its expected number of
draws. This module resolves that total into the individual values: how often the loop draws any one
element of the pool, and what those probabilities sum to across a family of pools.

The argument runs in three steps. Every draw is uniform over what is left, so an outcome's weight
depends only on how many draws it took (`evalDist_drawUntil_apply`); therefore the loop's law is a
function of the pool's *set* of values, not of the list presenting them
(`evalDist_drawUntil_congr`), and is invariant under relabelling by an acceptance-preserving
permutation (`evalDist_drawUntil_map_perm`). Swapping two values the acceptance test cannot tell
apart gives **exchangeability** (`evalDist_mem_drawUntil_congr`): they are equally likely to be
drawn. Two aggregate totals then pin the individual probabilities down completely, since the
accepting values share `min r (pool's supply)` draws between them
(`evalDist_mem_drawUntil_mul_countP`) and the rejecting values share what is left
(`evalDist_mem_drawUntil_mul_countP_not`).

`sum_evalDist_mem_erase_le` bounds the draws across a family of pools in a finite type `S`. For
each accepting value `v`, run the loop on the pool `Finset.univ.erase v`. Summed over all
accepting `v`, the probability that a fixed value is drawn is at most `r`: no single value is
drawn more than `r` times in expectation. `sum_lintegral_sum_map_erase_le` is its weighted form:
summed over the same pools, the expected total weight of the values drawn is at most `r` times
the total weight of `S`.

## Main statements

* `ProbComp.evalDist_drawUntil_apply`: on a pool without duplicates, every reachable outcome
  with `k` draws has probability `1 / n.descFactorial k`, where `n` is the size of the pool.
* `ProbComp.evalDist_drawUntil_congr`: for pools without duplicates, the law of the loop depends
  only on the set of values in the pool.
* `ProbComp.evalDist_mem_drawUntil_congr`: in a pool without duplicates, two values with the same
  acceptance are drawn with the same probability.
* `ProbComp.evalDist_mem_drawUntil_mul_countP`,
  `ProbComp.evalDist_mem_drawUntil_mul_countP_not`: the probability that one accepting, or one
  rejecting, value is drawn.
* `ProbComp.sum_evalDist_mem_erase_le`, `ProbComp.sum_lintegral_sum_map_erase_le`: the bounds
  across the pools `Finset.univ.erase v`.

## Implementation notes

Observing the drawn list itself, rather than a numeric summary of it, needs a σ-algebra on
`List S`. The laws take a discrete one as a hypothesis (`[DiscreteMeasurableSpace (List S)]`)
rather than fixing it globally. A caller that only needs a numeric summary of a draw chooses it
locally. The two laws that identify measures by their singletons (`evalDist_drawUntil_congr`,
`evalDist_drawUntil_map_perm`) and the results derived from them also need `[Countable S]`.
-/

public section

open scoped ENNReal
open MeasureTheory

namespace ProbComp

variable {S : Type}

/-! The laws below observe whole draws, so they take a discrete σ-algebra on lists as a hypothesis
rather than fixing one globally; a caller that only needs a numeric summary chooses it locally,
with `let : MeasurableSpace (List S) := ⊤`. -/
variable [MeasurableSpace (List S)] [DiscreteMeasurableSpace (List S)]

/-- **The loop is lossless.** It only ever samples an index of a nonempty pool, so its
successful-output measure is a probability measure. -/
theorem isProbabilityMeasure_evalDist_drawUntil (accept : S → Bool) (n : ℕ) :
    ∀ (r : ℕ) (l : List S), l.length = n → IsProbabilityMeasure 𝒟[drawUntil accept r l] := by
  rintro r l -
  induction r, l using drawUntil.induct accept with
  | case1 => rw [drawUntil_zero]; infer_instance
  | case2 => rw [drawUntil_nil]; infer_instance
  | case3 r x xs ih =>
      rw [drawUntil_cons]
      refine evalDist.isProbabilityMeasure_bind _ _ fun i => ?_
      have := ih i
      exact evalDist.isProbabilityMeasure_map _ Measurable.of_discrete

/-! ## The loop is uniform over its outcomes

Each draw is uniform over what is left, so any two runs that made the same number of draws are
equally likely, whatever they drew and whatever the pool's order was. `evalDist_drawUntil_apply`
records that: the weight of an outcome depends only on its length.

This is what makes the loop's law a function of the pool's *set* of values rather than of the list
presenting it, which the recursion on `List` otherwise hides. -/

/-- An unreachable outcome has zero mass. -/
private theorem evalDist_singleton_eq_zero {α : Type} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {mx : ProbComp α} {d : α} (hd : d ∉ support mx) :
    𝒟[mx] {d} = 0 :=
  evalDist.apply_eq_zero_of_disjoint_support _ MeasurableSet.of_discrete
    fun _ hx hmem => hd (hmem ▸ hx)

private theorem evalDist_cons_map_self (y : S) (mx : ProbComp (List S)) (d : List S) :
    𝒟[(y :: ·) <$> mx] {y :: d} = 𝒟[mx] {d} := by
  rw [evalDist_map_apply_of_discrete mx _ MeasurableSet.of_discrete,
    show (fun l : List S => y :: l) ⁻¹' {y :: d} = {d} from
      Set.ext fun l => by simp]

private theorem evalDist_cons_map_of_ne {y z : S} (hyz : y ≠ z) (mx : ProbComp (List S))
    (d : List S) : 𝒟[(y :: ·) <$> mx] {z :: d} = 0 :=
  evalDist_singleton_eq_zero (by simp [hyz])

private theorem evalDist_cons_map_nil (y : S) (mx : ProbComp (List S)) :
    𝒟[(y :: ·) <$> mx] {([] : List S)} = 0 :=
  evalDist_singleton_eq_zero (by simp)

omit [MeasurableSpace (List S)] [DiscreteMeasurableSpace (List S)] in
theorem ne_nil_of_mem_support_drawUntil_cons (accept : S → Bool) (r : ℕ) (x : S) (xs : List S)
    {d : List S} (hd : d ∈ support (drawUntil accept (r + 1) (x :: xs))) : d ≠ [] := by
  rintro rfl
  simpa using ((mem_support_drawUntil_cons_iff accept r x xs).mp hd).imp fun _ => And.left

/-- A uniform index draw averages its continuation's mass over the index. -/
private theorem evalDist_uniformFin_bind_apply {α : Type} [MeasurableSpace α]
    (n : ℕ) (f : Fin (n + 1) → ProbComp α) {s : Set α} (hs : MeasurableSet s) :
    𝒟[uniformFin n >>= f] s = (∑ i, 𝒟[f i] s) / (n + 1) := by
  rw [evalDist_bind_of_discrete,
    Measure.bind_apply hs (Measurable.of_discrete (f := fun i => 𝒟[f i])).aemeasurable,
    lintegral_evalDist_uniformFin]

/-- **Every outcome of a given length is equally likely.** Against a pool of `n` distinct values, a
run that made `d.length` draws has weight `1 / n.descFactorial d.length`: one over the number of
ordered choices those draws had. The weight does not depend on *what* was drawn, nor on the order
the pool was presented in. -/
theorem evalDist_drawUntil_apply (accept : S → Bool) (n : ℕ) :
    ∀ (r : ℕ) (l : List S), l.length = n → l.Nodup →
      ∀ d ∈ support (drawUntil accept r l),
        𝒟[drawUntil accept r l] {d} = ((n.descFactorial d.length : ℕ) : ℝ≥0∞)⁻¹ := by
  rintro r l rfl
  induction r, l using drawUntil.induct accept with
  | case1 | case2 => simp +contextual
  | case3 r x xs ih =>
      intro hnd d hd
      obtain ⟨i₀, hi₀, hrest⟩ := (mem_support_drawUntil_cons_iff accept r x xs).mp hd
      have ih := ih i₀ (hnd.eraseIdx _) _ hrest
      simp only [dite_eq_ite] at ih
      rw [hi₀, drawUntil_cons, evalDist_uniformFin_bind_apply _ _ MeasurableSet.of_discrete,
        Finset.sum_eq_single i₀ (fun i _ hne => evalDist_cons_map_of_ne
          (fun heq => hne (Fin.ext (hnd.getElem_inj_iff.mp heq))) _ _) (by simp),
        evalDist_cons_map_self, ih, List.length_eraseIdx_of_lt i₀.isLt, List.length_cons,
        List.length_cons, Nat.add_sub_cancel, Nat.succ_descFactorial_succ]
      push_cast
      rw [ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by finiteness)),
        ENNReal.div_eq_inv_mul]

/-! ## The law depends only on the pool's values

Every draw is uniform over what is left, so the order the pool was presented in is invisible.
`support_drawUntil_congr` says the reachable outcomes are the same for two nodup pools with the
same values, and with `evalDist_drawUntil_apply` that upgrades to `evalDist_drawUntil_congr`: the
whole law is a function of the pool's set of values. The support statement is the identity case of
`map_mem_support_drawUntil`, which relates two nodup pools matched by a permutation and is used
again for relabelling below. -/

omit [MeasurableSpace (List S)] [DiscreteMeasurableSpace (List S)] in
private theorem mem_eraseIdx_iff_of_nodup {l : List S} (hnd : l.Nodup) {i : ℕ}
    (hi : i < l.length) {y : S} : y ∈ l.eraseIdx i ↔ y ∈ l ∧ y ≠ l[i] := by
  classical rw [← hnd.erase_getElem i hi, hnd.mem_erase_iff, and_comm]

omit [MeasurableSpace (List S)] [DiscreteMeasurableSpace (List S)] in
/-- Relabelling the pool relabels its runs. Stated between two pools because the sub-pool a run
descends into is not itself closed under the relabelling; only the correspondence between the two
pools is. -/
theorem map_mem_support_drawUntil (accept : S → Bool) (σ : Equiv.Perm S) (n : ℕ) :
    ∀ (r : ℕ) (l l' : List S), l.length = n → l'.length = n → l.Nodup → l'.Nodup →
      (∀ y, y ∈ l ↔ σ y ∈ l') →
        ∀ d ∈ support (drawUntil (fun y => accept (σ y)) r l),
          d.map σ ∈ support (drawUntil accept r l') := by
  rintro r l l' rfl
  induction r, l using drawUntil.induct (fun y => accept (σ y)) generalizing l' with
  | case1 | case2 => simp +contextual
  | case3 r x xs ih =>
      intro hl' hnd hnd' hcorr d hd
      obtain ⟨x', xs', rfl⟩ := List.exists_cons_of_length_eq_add_one hl'
      obtain ⟨i, hdeq, hrest⟩ := (mem_support_drawUntil_cons_iff _ r x xs).mp hd
      obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem ((hcorr _).mp (List.getElem_mem i.isLt))
      rw [hdeq, List.map_cons, ← hjeq]
      refine (mem_support_drawUntil_cons_iff accept r x' xs').mpr ⟨⟨j, hj⟩, rfl, ?_⟩
      rw [List.tail_cons, hjeq]
      refine ih i _ (by grind) (hnd.eraseIdx _) (hnd'.eraseIdx _) (fun y => ?_) _ hrest
      rw [mem_eraseIdx_iff_of_nodup hnd i.isLt, mem_eraseIdx_iff_of_nodup hnd' hj, hjeq, hcorr y,
        Ne, Ne, σ.injective.eq_iff]

omit [MeasurableSpace (List S)] [DiscreteMeasurableSpace (List S)] in
/-- Two nodup pools holding the same values admit the same runs. -/
theorem support_drawUntil_congr (accept : S → Bool) (n : ℕ) :
    ∀ (r : ℕ) (l l' : List S), l.length = n → l'.length = n → l.Nodup → l'.Nodup →
      (∀ y, y ∈ l ↔ y ∈ l') →
        support (drawUntil accept r l) = support (drawUntil accept r l') := by
  refine fun r l l' hl hl' hnd hnd' hmem => Set.Subset.antisymm (fun d hd => ?_) fun d hd => ?_
  · simpa using map_mem_support_drawUntil accept (.refl S) n r l l' hl hl' hnd hnd' hmem d hd
  · simpa using map_mem_support_drawUntil accept (.refl S) n r l' l hl' hl hnd' hnd
      (fun y => (hmem y).symm) d hd

/-- **The loop's law depends only on the pool's values.** -/
theorem evalDist_drawUntil_congr [Countable S] (accept : S → Bool) (n : ℕ) (r : ℕ)
    (l l' : List S)
    (hl : l.length = n) (hl' : l'.length = n) (hnd : l.Nodup) (hnd' : l'.Nodup)
    (hmem : ∀ y, y ∈ l ↔ y ∈ l') :
    𝒟[drawUntil accept r l] = 𝒟[drawUntil accept r l'] := by
  have hsupp := support_drawUntil_congr accept n r l l' hl hl' hnd hnd' hmem
  refine Measure.ext_of_singleton fun d => ?_
  by_cases hd : d ∈ support (drawUntil accept r l)
  · rw [evalDist_drawUntil_apply accept n r l hl hnd d hd,
      evalDist_drawUntil_apply accept n r l' hl' hnd' d (hsupp ▸ hd)]
  · rw [evalDist_singleton_eq_zero hd,
      evalDist_singleton_eq_zero (hsupp ▸ hd)]

/-! ## Relabelling, and exchangeability within accept classes

Relabelling the pool relabels the run: `drawUntil_map` is a program identity, since the index the
loop samples does not depend on what the values are. Composed with `evalDist_drawUntil_congr` it
gives `evalDist_mem_drawUntil_congr`: two values of the pool that the acceptance test treats
alike are equally likely to be drawn. -/

omit [MeasurableSpace (List S)] [DiscreteMeasurableSpace (List S)] in
/-- A permutation preserving acceptance and the pool's values maps runs to runs, bijectively. -/
theorem map_mem_support_drawUntil_iff (accept : S → Bool) (σ : Equiv.Perm S)
    (hacc : ∀ y, accept (σ y) = accept y) (r : ℕ) (l : List S) (hnd : l.Nodup)
    (hmem : ∀ y, σ y ∈ l ↔ y ∈ l) {d : List S} :
    d.map σ ∈ support (drawUntil accept r l) ↔ d ∈ support (drawUntil accept r l) := by
  have hfun : (fun y => accept (σ y)) = accept := funext hacc
  have hfun' : (fun y => accept (σ.symm y)) = accept := by
    funext y; rw [← hacc (σ.symm y), Equiv.apply_symm_apply]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := map_mem_support_drawUntil accept σ.symm l.length r l l rfl rfl hnd hnd
      (fun y => by rw [← hmem (σ.symm y), Equiv.apply_symm_apply]) _ (by rwa [hfun'])
    simpa [List.map_map, Function.comp_def] using this
  · exact map_mem_support_drawUntil accept σ l.length r l l rfl rfl hnd hnd
      (fun y => (hmem y).symm) d (by rwa [hfun])

/-- Relabelling by a permutation that preserves acceptance and the pool's values leaves the law
alone. -/
theorem evalDist_drawUntil_map_perm [Countable S] (accept : S → Bool) (σ : Equiv.Perm S)
    (hacc : ∀ y, accept (σ y) = accept y) (r : ℕ) (l : List S) (hnd : l.Nodup)
    (hmem : ∀ y, σ y ∈ l ↔ y ∈ l) :
    𝒟[(·.map σ) <$> drawUntil accept r l] = 𝒟[drawUntil accept r l] := by
  refine Measure.ext_of_singleton fun d => ?_
  rw [evalDist_map_apply_of_discrete _ _ MeasurableSet.of_discrete,
    show (fun d : List S => d.map σ) ⁻¹' {d} = {d.map σ.symm} from
      Set.ext fun e => ⟨by rintro rfl; simp, by rintro rfl; simp⟩]
  by_cases hd : d ∈ support (drawUntil accept r l)
  · have hmem' : d.map σ.symm ∈ support (drawUntil accept r l) :=
      (map_mem_support_drawUntil_iff accept σ hacc r l hnd hmem).mp (by simpa using hd)
    rw [evalDist_drawUntil_apply accept l.length r l rfl hnd _ hmem',
      evalDist_drawUntil_apply accept l.length r l rfl hnd d hd, List.length_map]
  · refine (evalDist_singleton_eq_zero fun hmem' => hd ?_).trans
      (evalDist_singleton_eq_zero hd).symm
    have := (map_mem_support_drawUntil_iff accept σ hacc r l hnd hmem).mpr hmem'
    simpa using this

/-! ## Exchangeability -/

/-- **Exchangeability.** Two values of the pool that the acceptance test cannot tell apart are
equally likely to be drawn. -/
theorem evalDist_mem_drawUntil_congr [Countable S] (accept : S → Bool) (r : ℕ) (l : List S)
    (hnd : l.Nodup)
    {a b : S} (ha : a ∈ l) (hb : b ∈ l) (hab : accept a = accept b) :
    𝒟[drawUntil accept r l] {d | a ∈ d} = 𝒟[drawUntil accept r l] {d | b ∈ d} := by
  let _ : DecidableEq S := Classical.decEq S
  set σ : Equiv.Perm S := Equiv.swap a b with hσ
  have hacc : ∀ y, accept (σ y) = accept y := by grind
  have hmem : ∀ y, σ y ∈ l ↔ y ∈ l := by grind
  have hlaw := evalDist_drawUntil_map_perm accept σ hacc r l hnd hmem
  conv_rhs => rw [← hlaw]
  rw [evalDist_map_apply_of_discrete _ _ MeasurableSet.of_discrete,
    show (fun d : List S => d.map σ) ⁻¹' {d | b ∈ d} = {d | a ∈ d} from Set.ext fun d => by
      simpa [hσ] using List.mem_map_of_injective σ.injective (a := a) (l := d)]

/-! ## Per-element draw probabilities

Exchangeability pins the individual draw probabilities down completely, once the two aggregate
totals are known: over the whole pool they sum to the expected number of draws, and over the
pool's accepting values they sum to the number of accepting draws the loop makes. That number is
its budget or the pool's supply, whichever is smaller. -/

/-- A functional that agrees with another on every reachable output integrates the same. -/
private theorem lintegral_evalDist_congr_of_support {α : Type} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {f g : α → ℝ≥0∞} (mx : ProbComp α)
    (h : ∀ x ∈ support mx, f x = g x) : ∫⁻ x, f x ∂𝒟[mx] = ∫⁻ x, g x ∂𝒟[mx] :=
  lintegral_congr_ae (evalDist.ae_of_forall_mem_support mx _ MeasurableSet.of_discrete h)

/-- The weighted total of what a run drew, resolved into per-value draw probabilities. -/
theorem lintegral_sum_map_drawUntil [DecidableEq S] (accept : S → Bool) (r : ℕ) (l : List S)
    (hnd : l.Nodup) (g : S → ℝ≥0∞) :
    ∫⁻ d, (d.map g).sum ∂𝒟[drawUntil accept r l]
      = ∑ x ∈ l.toFinset, g x * 𝒟[drawUntil accept r l] {d | x ∈ d} := by
  have hpt : ∀ d ∈ support (drawUntil accept r l),
      (d.map g).sum = ∑ x ∈ l.toFinset, (if x ∈ d then g x else 0) := by
    intro d hd
    have hsub : ∀ y ∈ d, y ∈ l := mem_of_mem_support_drawUntil accept l.length r l rfl d hd
    have hdn : d.Nodup := nodup_of_mem_support_drawUntil accept l.length r l rfl hnd d hd
    rw [← Finset.sum_filter, show l.toFinset.filter (fun x => x ∈ d) = d.toFinset from
      Finset.ext fun x => by simpa using hsub x]
    exact (List.sum_toFinset g hdn).symm
  rw [lintegral_evalDist_congr_of_support _ hpt,
    lintegral_finsetSum _ fun _ _ => Measurable.of_discrete]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [show (fun d : List S => if x ∈ d then g x else 0)
      = Set.indicator {d : List S | x ∈ d} (fun _ => g x) from funext fun d => by
        by_cases hx : x ∈ d <;> simp [Set.indicator, hx],
    lintegral_indicator_const MeasurableSet.of_discrete, mul_comm]

/-- Summed over the pool, the draw probabilities are the expected number of draws. -/
theorem sum_evalDist_mem_drawUntil [DecidableEq S] (accept : S → Bool) (r : ℕ) (l : List S)
    (hnd : l.Nodup) :
    ∑ x ∈ l.toFinset, 𝒟[drawUntil accept r l] {d | x ∈ d}
      = NegHypergeom.expectedDraws l.length (l.countP accept) r := by
  have h := lintegral_sum_map_drawUntil accept r l hnd (fun _ => (1 : ℝ≥0∞))
  simp only [one_mul] at h
  rw [← h, lintegral_evalDist_congr_of_support (f := fun d : List S =>
      (d.map (fun _ => (1 : ℝ≥0∞))).sum) (g := fun d => (d.length : ℝ≥0∞)) _ fun d _ => by simp,
    ← lintegral_evalDist_map_of_discrete (drawUntil accept r l) (f := List.length)
      (g := fun n : ℕ => (n : ℝ≥0∞)),
    lintegral_evalDist_length_drawUntil accept l.length r l rfl]

/-- Summed over the pool's accepting values, they are the number of accepting values the loop
collects: its budget, or the pool's supply. -/
theorem sum_evalDist_mem_drawUntil_accept [DecidableEq S] (accept : S → Bool) (r : ℕ)
    (l : List S) (hnd : l.Nodup) :
    ∑ x ∈ l.toFinset.filter (fun x => accept x), 𝒟[drawUntil accept r l] {d | x ∈ d}
      = ((min r (l.countP accept) : ℕ) : ℝ≥0∞) := by
  have hg := lintegral_sum_map_drawUntil accept r l hnd (fun x => if accept x then 1 else 0)
  rw [Finset.sum_filter]
  simp only [ite_mul, one_mul, zero_mul] at hg
  rw [← hg, lintegral_evalDist_congr_of_support _ (fun d hd => ?_), lintegral_const,
    (isProbabilityMeasure_evalDist_drawUntil accept l.length r l rfl).measure_univ, mul_one]
  rw [← countP_of_mem_support_drawUntil accept l.length r l rfl d hd]
  simp [List.countP_eq_sum_map, Nat.cast_list_sum, Function.comp_def]

omit [MeasurableSpace (List S)] [DiscreteMeasurableSpace (List S)] in
private theorem card_filter_toFinset [DecidableEq S] (l : List S) (hnd : l.Nodup) (p : S → Bool) :
    (l.toFinset.filter (fun x => p x)).card = l.countP p := by
  rw [← List.toFinset_filter, List.toFinset_card_of_nodup (hnd.filter _),
    List.countP_eq_length_filter]

/-- **The accepting values are drawn with equal probability**, so each is drawn as often as the
loop's accepting draws allow, divided by the pool's supply of them. -/
theorem evalDist_mem_drawUntil_mul_countP [Countable S] (accept : S → Bool) (r : ℕ)
    (l : List S) (hnd : l.Nodup) {x : S} (hx : x ∈ l) (hacc : accept x) :
    𝒟[drawUntil accept r l] {d | x ∈ d} * (l.countP accept : ℝ≥0∞)
      = ((min r (l.countP accept) : ℕ) : ℝ≥0∞) := by
  let _ : DecidableEq S := Classical.decEq S
  have hconst : ∀ y ∈ l.toFinset.filter (fun y => accept y),
      𝒟[drawUntil accept r l] {d | y ∈ d} = 𝒟[drawUntil accept r l] {d | x ∈ d} := by
    intro y hy
    rw [Finset.mem_filter, List.mem_toFinset] at hy
    exact evalDist_mem_drawUntil_congr accept r l hnd hy.1 hx (by rw [hy.2, hacc])
  rw [← sum_evalDist_mem_drawUntil_accept accept r l hnd, Finset.sum_congr rfl hconst,
    Finset.sum_const, card_filter_toFinset l hnd accept, nsmul_eq_mul, mul_comm]

/-- The rejecting values likewise, with the loop's remaining draws to share out. -/
theorem evalDist_mem_drawUntil_mul_countP_not [Countable S] (accept : S → Bool) (r : ℕ)
    (l : List S) (hnd : l.Nodup) {x : S} (hx : x ∈ l) (hrej : accept x = false) :
    𝒟[drawUntil accept r l] {d | x ∈ d} * (l.countP (fun y => !accept y) : ℝ≥0∞)
        + ((min r (l.countP accept) : ℕ) : ℝ≥0∞)
      = NegHypergeom.expectedDraws l.length (l.countP accept) r := by
  let _ : DecidableEq S := Classical.decEq S
  have hconst : ∀ y ∈ l.toFinset.filter (fun y => ¬ (accept y = true)),
      𝒟[drawUntil accept r l] {d | y ∈ d} = 𝒟[drawUntil accept r l] {d | x ∈ d} := by
    intro y hy
    rw [Finset.mem_filter, List.mem_toFinset] at hy
    exact evalDist_mem_drawUntil_congr accept r l hnd hy.1 hx
      (by simpa [hrej] using hy.2)
  have hcard : (l.toFinset.filter (fun y => ¬ (accept y = true))).card
      = l.countP (fun y => !accept y) := by
    simpa using card_filter_toFinset l hnd (fun y => !accept y)
  rw [← sum_evalDist_mem_drawUntil accept r l hnd,
    ← Finset.sum_filter_add_sum_filter_not l.toFinset (fun y => accept y),
    sum_evalDist_mem_drawUntil_accept accept r l hnd, Finset.sum_congr rfl hconst,
    Finset.sum_const, nsmul_eq_mul, hcard]
  ring

/-! ## The column bound

Here a *column* is the finite type `S`, and an accepting value `v` of `S` is a *centre*. The loop
centred on `v` draws from the rest of the column, the pool `Finset.univ.erase v`. A fixed value
`x` can be drawn by the loops of many centres. `sum_evalDist_mem_erase_le` says that the
expected number of centres whose loop draws `x` is at most `r`, the budget of a single loop.

That is the counting step of a *weighted* cost bound: charge each drawn value a weight, and the
column's total charge is at most `r` times the column's total weight, whatever the weights are. -/

section Column

variable [DecidableEq S] [Fintype S]

omit [DecidableEq S] [Fintype S] in
/-- A value outside the pool is never drawn. -/
theorem evalDist_mem_drawUntil_eq_zero (a : S → Bool) (r : ℕ) (l : List S) {x : S}
    (hx : x ∉ l) : 𝒟[drawUntil a r l] {d | x ∈ d} = 0 :=
  evalDist.apply_eq_zero_of_disjoint_support _ MeasurableSet.of_discrete fun d hd hxd =>
    hx (mem_of_mem_support_drawUntil a l.length r l rfl d hd x hxd)

omit [MeasurableSpace (List S)] [DiscreteMeasurableSpace (List S)] in
/-- Removing an accepting value `v` from `S` leaves one accepting value fewer. -/
theorem countP_toList_erase (a : S → Bool) {v : S} (hv : a v) :
    ((Finset.univ.erase v).toList).countP a = (Finset.univ.filter fun y => a y).card - 1 := by
  rw [Finset.countP_toList, Finset.filter_erase, Finset.card_erase_of_mem (by simpa using hv)]

omit [MeasurableSpace (List S)] [DiscreteMeasurableSpace (List S)] in
/-- Removing one value from `S` leaves `Fintype.card S - 1` values. -/
theorem length_toList_erase (v : S) :
    ((Finset.univ.erase v).toList).length = Fintype.card S - 1 := by
  rw [Finset.length_toList, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]

omit [MeasurableSpace (List S)] [DiscreteMeasurableSpace (List S)] in
/-- Removing an accepting value `v` from `S` leaves all rejecting values of `S`. -/
theorem countP_not_toList_erase (a : S → Bool) {v : S} (hv : a v) :
    ((Finset.univ.erase v).toList).countP (fun y => !a y)
      = Fintype.card S - (Finset.univ.filter fun y => a y).card := by
  rw [Finset.countP_toList, Finset.filter_erase, Finset.erase_eq_of_notMem (by simp [hv]),
    ← Finset.card_univ, ← Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun y => a y)]
  simp

/-- **The column bound.** Summed over the accepting centres of a column, the chance that a
resampling loop starting there draws a fixed value `x` is at most the loop's own budget. -/
theorem sum_evalDist_mem_erase_le (a : S → Bool) (r : ℕ) (x : S) :
    ∑ v ∈ Finset.univ.filter (fun v => a v),
        𝒟[drawUntil a r ((Finset.univ.erase v).toList)] {d | x ∈ d}
      ≤ (r : ℝ≥0∞) := by
  set A : Finset S := Finset.univ.filter (fun v => a v) with hA
  -- It is enough that each term is at most `r` divided by the number of terms.
  have hsum {B : Finset S} (h : ∀ v ∈ B, 𝒟[drawUntil a r ((Finset.univ.erase v).toList)]
      {d | x ∈ d} ≤ (r : ℝ≥0∞) / B.card) :
      ∑ v ∈ B, 𝒟[drawUntil a r ((Finset.univ.erase v).toList)] {d | x ∈ d} ≤ (r : ℝ≥0∞) :=
    (Finset.sum_le_card_nsmul _ _ _ h).trans (by rw [nsmul_eq_mul]; exact ENNReal.mul_div_le)
  by_cases hax : a x
  · -- `x` accepts: only the other accepting centres can draw it, and they share out the loop's
    -- accepting draws.
    have hxA : x ∈ A := by simpa [hA] using hax
    rw [← Finset.sum_erase A (a := x) (evalDist_mem_drawUntil_eq_zero a r _ (by simp))]
    refine hsum fun v hv => ?_
    obtain ⟨hvx, hvA⟩ := Finset.mem_erase.mp hv
    have h := evalDist_mem_drawUntil_mul_countP a r _ (Finset.nodup_toList (Finset.univ.erase v))
      (by simp [hvx.symm]) hax
    rw [countP_toList_erase a (by simpa [hA] using hvA), ← hA, ← Finset.card_erase_of_mem hxA] at h
    rw [ENNReal.le_div_iff_mul_le (.inl (by simpa using Finset.ne_empty_of_mem hv))
      (.inl (by finiteness)), h]
    exact_mod_cast min_le_left ..
  · -- `x` rejects: every accepting centre can draw it.
    have hHlt : A.card < Fintype.card S :=
      Finset.card_lt_univ_of_notMem (x := x) (by simpa [hA] using hax)
    rcases Nat.lt_or_ge r A.card with hrH | hHr
    · refine hsum fun v hv => ?_
      have hav : a v := by simpa [hA] using hv
      have h := evalDist_mem_drawUntil_mul_countP_not a r _
        (Finset.nodup_toList (Finset.univ.erase v)) (x := x)
        (by simpa using fun h : x = v => hax (h ▸ hav)) (by simpa using hax)
      rw [countP_not_toList_erase a hav, countP_toList_erase a hav, length_toList_erase, ← hA,
        min_eq_left (by omega)] at h
      have hle := h.trans_le (NegHypergeom.expectedDraws_le (by omega))
      have hA0 : (A.card : ℝ≥0∞) ≠ 0 := by simpa using Finset.ne_empty_of_mem hv
      have hc : ((A.card - 1 : ℕ) : ℝ≥0∞) + 1 = A.card := by exact_mod_cast (by omega)
      have hN : ((Fintype.card S - 1 : ℕ) : ℝ≥0∞) + 1 = (Fintype.card S - A.card : ℕ) + A.card := by
        exact_mod_cast (by omega)
      rw [hc, hN, mul_add, ENNReal.add_div, ENNReal.mul_div_cancel_right hA0 (by finiteness),
        ENNReal.add_le_add_iff_right (by finiteness), ENNReal.mul_div_right_comm] at hle
      exact (ENNReal.mul_le_mul_iff_left (by exact_mod_cast (by omega)) (by finiteness)).mp hle
    · calc _ ≤ ∑ _v ∈ A, (1 : ℝ≥0∞) := Finset.sum_le_sum fun v _ => evalDist_apply_le_one _ _
        _ ≤ (r : ℝ≥0∞) := by simpa using hHr

/-- **The weighted column bound.** Charge every drawn value a weight; summed over the accepting
centres, a column's expected charge is at most `r` times the column's total weight, whatever the
weights are.

This is the form a weighted cost bound consumes: `sum_evalDist_mem_erase_le` says no value is
drawn more than `r` times across the centres, and weights are then just linear. -/
theorem sum_lintegral_sum_map_erase_le (a : S → Bool) (r : ℕ) (g : S → ℝ≥0∞) :
    ∑ v ∈ Finset.univ.filter (fun v => a v),
        ∫⁻ d, (d.map g).sum ∂𝒟[drawUntil a r ((Finset.univ.erase v).toList)]
      ≤ (r : ℝ≥0∞) * ∑ x : S, g x := by
  have hterm (v : S) :
      ∫⁻ d, (d.map g).sum ∂𝒟[drawUntil a r ((Finset.univ.erase v).toList)]
        = ∑ x : S, g x * 𝒟[drawUntil a r ((Finset.univ.erase v).toList)] {d | x ∈ d} := by
    rw [lintegral_sum_map_drawUntil a r _ (Finset.nodup_toList _) g, Finset.toList_toFinset]
    refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
    rw [evalDist_mem_drawUntil_eq_zero a r _ (by simpa using hx), mul_zero]
  simp_rw [hterm]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← Finset.mul_sum, mul_comm]
  gcongr
  exact sum_evalDist_mem_erase_le a r x

end Column

end ProbComp
