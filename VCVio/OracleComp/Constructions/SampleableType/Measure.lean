/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.OracleComp.Constructions.SampleableType.Basic
public import VCVio.OracleComp.Constructions.Replicate.Basic
public import VCVio.OracleComp.EvalDist.Measure
public import VCVio.OracleComp.SimSemantics.Measure
public import ToCslib.MeasureTheory.MeasurableSpace.Instances
import VCVio.EvalDist.Monad.DependentTable
import VCVio.EvalDist.Monad.Measure
import VCVio.EvalDist.ProbabilityBounds
import Mathlib.Logic.Equiv.Bool

/-!
# Measure laws for uniform sampling constructions

This file computes probabilities for the canonical uniform sampler `$ᵗ α` of a
`SampleableType`, defined in `VCVio/OracleComp/Constructions/SampleableType/Basic.lean`. An event
of a uniform sample has probability equal to the number of elements that satisfy it divided by
the size of `α`. The lemmas turn comparisons of such probabilities with fractions into
comparisons of counts, characterize probability one and zero, and transport uniform samples along
bijections and equivalences. Finite-range sampling and transport through an equivalence keep the
uniform output measure.

The file also shows that overwriting coordinates of a uniform table with independent uniform
values leaves it uniform, that every sampler of a type has the same output measure, and that
answering queries with `uniformSampleImpl` keeps the output measure of a computation whose
oracles have uniform answers.

## Main statements

* `SampleableType.prEvent_uniformSample`: a decidable event of `$ᵗ α` has probability
  `(number of elements satisfying it) / Fintype.card α`.
* `SampleableType.evalDist_uniformSample_eq_encard_div`,
  `SampleableType.evalDist_uniformSample_le_encard_div`,
  `SampleableType.evalDist_uniformSample_le_of_encard_le`: the mass of a set under `$ᵗ α`.
* `SampleableType.natCast_mul_prEvent_le_sum_prEvent_of_le_card_filter`: double counting. If
  every bad sample satisfies at least `k` events of a finite family, then `k` times the bad
  probability is at most the sum of the probabilities of the events.
* `SampleableType.natCast_card_mul_prEvent_uniformSample_bind`: averaging over a uniform first
  draw. The number of draws times the probability of an event after the draw is the sum of its
  probabilities after each draw.
* `SampleableType.evalDistEq_uniformSample_pair_of_bijective`: two independent uniform draws
  combined by a bijection are one uniform draw.
* `SampleableType.evalDistEq_uniformSample_vector_append`,
  `SampleableType.evalDistEq_uniformSample_bitVec_append`: a uniform `List.Vector` of length
  `m + n`, or `BitVec` of width `m + n`, is the append of independent uniform parts of sizes `m`
  and `n`.
* `SampleableType.prEvent_uniformSample_prod_update`,
  `SampleableType.prEvent_uniformSample_prod_update_update`: overwriting one or two coordinates of
  the table in a uniform pair of a value and a table with independent uniform values leaves the
  pair uniform.
* `SampleableType.evalDist_uniformSample_inst_irrel`: every uniform sampler of a type has the same
  output measure. Statements about `$ᵗ α` therefore do not depend on the chosen sampler.
* `ProbComp.evalDist_decide_eq_uniformBool_half`: if the distribution of a guess does not depend
  on a fair hidden bit, the guess is correct with probability one half.
* `uniformSampleImpl.evalDist_simulateQ`: answering every query with `uniformSampleImpl` keeps the
  output measure when the oracles of `spec` have uniform answers.

## Implementation notes

There are two bounds on the mass of a set under a uniform sample, and they differ in where the
numerator comes from. `SampleableType.evalDist_uniformSample_le_of_encard_le` takes a bound `k`
fixed in advance, and `SampleableType.evalDist_uniformSample_le_encard_div` takes the set's own
cardinality. An argument that bounds the mass of a different set at every step has no single `k`
to supply, and it needs the second. The second has denominator `Nat.card` rather than
`Fintype.card` because `SampleableType` yields only `Finite` (`SampleableType.finite`).

`SampleableType.evalDist_uniformSample_eq_encard_div` is the exact form, which a tightness
argument needs because an inequality in the wrong direction is of no use there. It is stated for
a `Fintype`, with a `Fintype.card` denominator. Exactness does not need that hypothesis: the same
equality holds with `Nat.card` under the `Finite` that `SampleableType` yields alone.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SampleableType

/-- Every singleton of a uniform finite sample has the reciprocal cardinality mass. -/
@[simp↓ high, grind norm↓]
theorem evalDist_uniformSample_singleton {α : Type} [SampleableType α] [_root_.Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (x : α) :
    𝒟[($ᵗ α : ProbComp α)] {x} = (Fintype.card α : ENNReal)⁻¹ := by
  rw [evalDist_uniformSample, uniformOn_univ_apply_singleton]

/-- A uniform finite sample integrates a function to its average. -/
theorem lintegral_uniformSample {α : Type} [SampleableType α] [_root_.Fintype α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] (f : α → ENNReal) :
    ∫⁻ x, f x ∂𝒟[($ᵗ α : ProbComp α)] = (∑ x, f x) / Fintype.card α := by
  rw [lintegral_fintype]
  simp_rw [evalDist_uniformSample_singleton]
  rw [← Finset.sum_mul, div_eq_mul_inv]

/-- A uniform finite sample lands in a set of at most `k` elements with probability at most
`k / |α|`. -/
theorem evalDist_uniformSample_le_of_encard_le {α : Type} [SampleableType α] [_root_.Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (S : Set α) (k : ℕ)
    (hS : S.encard ≤ (k : ℕ∞)) :
    𝒟[($ᵗ α : ProbComp α)] S ≤ (k : ENNReal) / Fintype.card α := by
  rw [evalDist_uniformSample, ProbabilityTheory.uniformOn_univ,
    MeasureTheory.Measure.count_apply MeasurableSet.of_discrete]
  gcongr
  exact (ENat.toENNReal_le.mpr hS).trans_eq (by simp)

/-- A uniform finite sample lands in a set with exactly its cardinality's share of the mass. -/
theorem evalDist_uniformSample_eq_encard_div {α : Type} [SampleableType α] [_root_.Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (S : Set α) :
    𝒟[($ᵗ α : ProbComp α)] S = (S.encard : ENNReal) / Fintype.card α := by
  rw [evalDist_uniformSample, ProbabilityTheory.uniformOn_univ,
    MeasureTheory.Measure.count_apply MeasurableSet.of_discrete]

/-- A uniform finite sample lands in a set with at most its own cardinality's share of the mass:
`S.encard / Nat.card α`. -/
theorem evalDist_uniformSample_le_encard_div {α : Type} [SampleableType α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (S : Set α) :
    𝒟[($ᵗ α : ProbComp α)] S ≤ (S.encard : ENNReal) / Nat.card α := by
  let _ : _root_.Fintype α := Fintype.ofFinite α
  have hfin := Set.toFinite S
  refine le_trans (evalDist_uniformSample_le_of_encard_le S hfin.toFinset.card
    (le_of_eq hfin.encard_eq_coe_toFinset_card)) ?_
  rw [Nat.card_eq_fintype_card, hfin.encard_eq_coe_toFinset_card]
  simp

/-- A uniform finite sample satisfies a decidable event with its accepted fraction of outputs. -/
@[simp↓ high, grind norm↓]
theorem prEvent_uniformSample {α : Type} [SampleableType α] [_root_.Fintype α]
    (p : α → Prop) [DecidablePred p] :
    Pr{let x ← $ᵗ α}[p x] = (Finset.univ.filter p).card / (Fintype.card α : ENNReal) := by
  classical
  let : MeasurableSpace α := ⊤
  rw [prEvent_eq_evalDist_of_discrete, SampleableType.evalDist_uniformSample, uniformOn_univ]
  have hset : {x | p x} = (Finset.univ.filter p : Finset α) := by ext x; simp
  rw [hset, Measure.count_apply_finset]

/-- The finite sampler directly denotes a uniform measure. -/
theorem evalDist_fin (n : ℕ) :
    𝒟[(SampleableType.Fin n).selectElem] = uniformOn Set.univ :=
  (SampleableType.Fin n).evalDist_selectElem_eq_uniform

/-- A sample from any nonempty `Fin n` denotes its uniform measure. -/
theorem evalDist_fin_neZero (n : ℕ) [NeZero n] :
    𝒟[$ᵗ (_root_.Fin n)] = uniformOn Set.univ := by
  exact SampleableType.evalDist_uniformSample

/-- Transporting a uniformly distributed sampler through an equivalence stays uniform. -/
theorem evalDist_ofEquiv {α β : Type} [SampleableType α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (e : α ≃ β) :
    𝒟[(SampleableType.ofEquiv e).selectElem] = uniformOn Set.univ :=
  (SampleableType.ofEquiv e).evalDist_selectElem_eq_uniform

/-- Finite enumeration gives a uniform sampler. -/
theorem evalDist_finEnum {α : Type} [h : FinEnum α] [_root_.Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] :
    𝒟[(FinEnum.SampleableType α).selectElem] = uniformOn Set.univ :=
  (FinEnum.SampleableType α).evalDist_selectElem_eq_uniform

/-- Independent uniform samples give the uniform measure on a product type. -/
theorem evalDist_prod {α β : Type} [SampleableType α] [SampleableType β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β] :
    𝒟[$ᵗ (α × β)] = uniformOn Set.univ :=
  SampleableType.evalDist_uniformSample

/-- A sampled bit vector has the uniform measure. -/
@[simp]
theorem evalDist_bitVec (n : ℕ) :
    𝒟[$ᵗ BitVec n] = uniformOn Set.univ :=
  SampleableType.evalDist_uniformSample

/-! ## Counting events of a uniform sample -/

/-- A uniform sample satisfies an event with probability one exactly when every element does. -/
theorem prEvent_uniformSample_eq_one_iff {α : Type} [SampleableType α] (p : α → Prop) :
    Pr{let x ← $ᵗ α}[p x] = 1 ↔ ∀ x, p x := by
  rw [OracleComp.prEvent_eq_one_iff, support_uniformSample]
  simp

/-- A uniform sample satisfies an event with probability zero exactly when no element does. -/
theorem prEvent_uniformSample_eq_zero_iff {α : Type} [SampleableType α] (p : α → Prop) :
    Pr{let x ← $ᵗ α}[p x] = 0 ↔ ∀ x, ¬ p x := by
  rw [OracleComp.prEvent_eq_zero_iff, support_uniformSample]
  simp

/-- A uniform sample satisfies an event with positive probability exactly when some element
does. -/
theorem prEvent_uniformSample_pos_iff {α : Type} [SampleableType α] (p : α → Prop) :
    0 < Pr{let x ← $ᵗ α}[p x] ↔ ∃ x, p x := by
  rw [OracleComp.prEvent_pos_iff, support_uniformSample]
  simp

/-- The probability of drawing one particular element uniformly. -/
theorem prEvent_uniformSample_eq_singleton {α : Type} [SampleableType α] [_root_.Fintype α]
    (a : α) : Pr{let x ← $ᵗ α}[x = a] = (Fintype.card α : ℝ≥0∞)⁻¹ := by
  let : MeasurableSpace α := ⊤
  rw [prEvent_eq_evalDist_singleton, evalDist_uniformSample_singleton]

/-- The probability of drawing one particular element uniformly, with the element on the left of
the equation. -/
theorem prEvent_uniformSample_eq_singleton' {α : Type} [SampleableType α] [_root_.Fintype α]
    (a : α) : Pr{let x ← $ᵗ α}[a = x] = (Fintype.card α : ℝ≥0∞)⁻¹ := by
  rw [← prEvent_uniformSample_eq_singleton a]
  exact prEvent_congr _ _ _ fun _ => eq_comm

/-- A uniform sample is among `q` fixed elements with probability at most `q / |α|`. -/
theorem prEvent_uniformSample_exists_eq_le {α : Type} [SampleableType α] [_root_.Fintype α]
    {q : ℕ} (f : _root_.Fin q → α) : Pr{let x ← $ᵗ α}[∃ i, f i = x] ≤ q / Fintype.card α := by
  refine (prEvent_exists_le_card_mul ($ᵗ α) (fun i x => f i = x)
    fun i => (prEvent_uniformSample_eq_singleton' (f i)).le).trans (le_of_eq ?_)
  simp [div_eq_mul_inv]

/-- A uniform sample lies in a list with probability at most its length over `|α|`. -/
theorem prEvent_uniformSample_mem_le {α : Type} [SampleableType α] [_root_.Fintype α]
    (l : List α) : Pr{let x ← $ᵗ α}[x ∈ l] ≤ l.length / Fintype.card α :=
  le_of_eq_of_le (prEvent_congr _ _ _ fun _ => List.mem_iff_get)
    (prEvent_uniformSample_exists_eq_le l.get)

/-- Each length-`n` list is drawn by `n` independent uniform samples with probability
`(|α| ^ n)⁻¹`. -/
theorem prEvent_replicate_uniformSample {α : Type} [SampleableType α] [_root_.Fintype α]
    {n : ℕ} {xs : List α} (hlen : xs.length = n) :
    Pr{let v ← OracleComp.replicate n ($ᵗ α)}[v = xs] =
      ((Fintype.card α ^ n : ℕ) : ℝ≥0∞)⁻¹ := by
  induction n generalizing xs with
  | zero =>
      obtain rfl : xs = [] := List.eq_nil_of_length_eq_zero hlen
      simp [OracleComp.replicate_zero]
  | succ n ih =>
      obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
      rw [OracleComp.replicate_succ_bind, OracleComp.prEvent_bind_eq_mul_of_unique _ _ y _
        fun x' _ hx' => by
          obtain ⟨xs, -, hxs⟩ := (mem_support_bind_iff _ _ _).mp hx'
          exact (List.cons.inj ((mem_support_pure_iff' (m := ProbComp) _ _).mp hxs)).1]
      simp only [prEvent_norm, List.cons.injEq, true_and]
      rw [prEvent_uniformSample_eq_singleton, ih (by simpa using hlen), pow_succ', Nat.cast_mul,
        ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _))]

/-- The probability of drawing one particular element uniformly, with the `Nat.card`
denominator that the `Finite` yielded by `SampleableType` supports. -/
theorem prEvent_uniformSample_eq_singleton_natCard {α : Type} [SampleableType α] (a : α) :
    Pr{let x ← $ᵗ α}[x = a] = (Nat.card α : ℝ≥0∞)⁻¹ := by
  let : _root_.Fintype α := Fintype.ofFinite α
  rw [prEvent_uniformSample_eq_singleton, Nat.card_eq_fintype_card]

/-- An injective image of a uniform sample takes any one value with probability at most the
reciprocal of the cardinality of the sample space. -/
theorem prEvent_uniformSample_apply_eq_le {α β : Type} [SampleableType α] {f : α → β}
    (hf : Function.Injective f) (b : β) :
    Pr{let x ← $ᵗ α}[f x = b] ≤ (Nat.card α : ℝ≥0∞)⁻¹ := by
  by_cases h : ∃ a, f a = b
  · obtain ⟨a, rfl⟩ := h
    rw [← prEvent_uniformSample_eq_singleton_natCard a]
    exact prEvent_mono _ _ _ fun _ hx ↦ hf hx
  · rw [(prEvent_uniformSample_eq_zero_iff _).2 fun x hx ↦ h ⟨x, hx⟩]
    exact zero_le

section counting

variable {α : Type} [SampleableType α] [_root_.Fintype α] (p : α → Prop) [DecidablePred p]

/-- A uniform event is below a fraction of the sample space exactly when the count is. -/
theorem prEvent_uniformSample_lt_div_iff {c : ℕ} :
    Pr{let x ← $ᵗ α}[p x] < c / (Fintype.card α : ℝ≥0∞) ↔
      (Finset.univ.filter p).card < c := by
  rw [prEvent_uniformSample, ENNReal.div_lt_div_iff_left (by simp) (by simp)]
  exact Nat.cast_lt

/-- A uniform event is at most a fraction of the sample space exactly when the count is. -/
theorem prEvent_uniformSample_le_div_iff {c : ℕ} :
    Pr{let x ← $ᵗ α}[p x] ≤ c / (Fintype.card α : ℝ≥0∞) ↔
      (Finset.univ.filter p).card ≤ c := by
  rw [← not_lt, prEvent_uniformSample, ENNReal.div_lt_div_iff_left (by simp) (by simp),
    Nat.cast_lt, not_lt]

/-- A fraction of the sample space is below a uniform event exactly when the count is. -/
theorem div_lt_prEvent_uniformSample_iff {c : ℕ} :
    c / (Fintype.card α : ℝ≥0∞) < Pr{let x ← $ᵗ α}[p x] ↔
      c < (Finset.univ.filter p).card := by
  rw [prEvent_uniformSample, ENNReal.div_lt_div_iff_left (by simp) (by simp)]
  exact Nat.cast_lt

/-- A fraction of the sample space is at most a uniform event exactly when the count is. -/
theorem div_le_prEvent_uniformSample_iff {c : ℕ} :
    c / (Fintype.card α : ℝ≥0∞) ≤ Pr{let x ← $ᵗ α}[p x] ↔
      c ≤ (Finset.univ.filter p).card := by
  rw [← not_lt, prEvent_uniformSample, ENNReal.div_lt_div_iff_left (by simp) (by simp),
    Nat.cast_lt, not_lt]

/-- A uniform event equals a fraction of the sample space exactly when the count does. -/
theorem prEvent_uniformSample_eq_div_iff {c : ℕ} :
    Pr{let x ← $ᵗ α}[p x] = c / (Fintype.card α : ℝ≥0∞) ↔
      (Finset.univ.filter p).card = c := by
  rw [le_antisymm_iff, prEvent_uniformSample_le_div_iff, div_le_prEvent_uniformSample_iff,
    le_antisymm_iff]

/-- A uniform event as a real-valued fraction. -/
theorem prEvent_uniformSample_eq_ofReal :
    Pr{let x ← $ᵗ α}[p x] =
      ENNReal.ofReal ((Finset.univ.filter p).card / Fintype.card α : ℝ) := by
  rw [prEvent_uniformSample, ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos)]
  simp

end counting

open Classical in
/-- **Double counting for uniform events.** Let `t` be a finite set and `k` a natural number.
If every sample `x` with `bad x` satisfies `rel l x` for at least `k` elements `l ∈ t`, then
`k · Pr[bad] ≤ ∑ l ∈ t, Pr[rel l]` for a uniform sample. -/
theorem natCast_mul_prEvent_le_sum_prEvent_of_le_card_filter {α ι : Type} [SampleableType α]
    (t : Finset ι) (bad : α → Prop) (rel : ι → α → Prop) (k : ℕ)
    (h : ∀ x, bad x → k ≤ (t.filter fun l ↦ rel l x).card) :
    (k : ℝ≥0∞) * Pr{let x ← $ᵗ α}[bad x] ≤ ∑ l ∈ t, Pr{let x ← $ᵗ α}[rel l x] := by
  classical
  let : _root_.Fintype α := Fintype.ofFinite α
  have hc : k * (Finset.univ.filter bad).card ≤
      ∑ l ∈ t, (Finset.univ.filter (rel l)).card := by
    calc
      k * (Finset.univ.filter bad).card = ∑ x ∈ Finset.univ.filter bad, k := by
        simp [Nat.mul_comm]
      _ ≤ ∑ x ∈ Finset.univ.filter bad, (t.filter fun l ↦ rel l x).card :=
        Finset.sum_le_sum fun x hx ↦ h x (Finset.mem_filter.mp hx).2
      _ ≤ ∑ x : α, (t.filter fun l ↦ rel l x).card :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros; omega)
      _ = ∑ l ∈ t, (Finset.univ.filter (rel l)).card := by
        simp only [Finset.card_filter]
        exact Finset.sum_comm
  simp_rw [prEvent_uniformSample]
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← mul_assoc]
  gcongr
  exact_mod_cast hc

/-- Averaging over a uniform first draw: the number of possible draws times the probability of an
event after the draw is the sum, over the draws, of the event's probability after each one. -/
theorem natCast_card_mul_prEvent_uniformSample_bind {α β : Type} [SampleableType α]
    [_root_.Fintype α] (oa : α → ProbComp β) (p : β → Prop) :
    (Fintype.card α : ℝ≥0∞) * Pr{let y ← ($ᵗ α : ProbComp α) >>= oa}[p y] =
      ∑ x, Pr{let y ← oa x}[p y] := by
  rw [prEvent_bind_eq_sum_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [prEvent_uniformSample_eq_singleton, ← mul_assoc,
    ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]

/-! ## Transport between uniform samples -/

section transport

variable {α β γ : Type} [SampleableType α] [SampleableType β]

/-- A bijection of sample spaces carries a uniform sample to a uniform sample. -/
theorem map_uniformSample_evalDistEq_of_bijective {f : α → β} (hf : Function.Bijective f) :
    f <$> ($ᵗ α : ProbComp α) =ᵈ ($ᵗ β : ProbComp β) := by
  let : MeasurableSpace α := ⊤
  let : MeasurableSpace β := ⊤
  have h : 𝒟[f <$> ($ᵗ α : ProbComp α)] = 𝒟[($ᵗ β : ProbComp β)] := by
    rw [evalDist_map_of_discrete, evalDist_uniformSample, evalDist_uniformSample]
    exact map_uniformOn_univ_of_bijective Measurable.of_discrete hf
  exact EvalDistEq.of_evalDist_eq h

/-- A uniform sample, read as a function on `Unit`, is a uniform function on `Unit`. -/
theorem map_const_uniformSample_evalDistEq [SampleableType (Unit → α)] :
    (fun a (_ : Unit) => a) <$> ($ᵗ α : ProbComp α) =ᵈ ($ᵗ (Unit → α) : ProbComp (Unit → α)) :=
  map_uniformSample_evalDistEq_of_bijective
    ⟨fun _ _ h => congrFun h (), fun f => ⟨f (), by funext u; cases u; rfl⟩⟩

/-- Transport a uniform event along a bijection of sample spaces. -/
theorem prEvent_uniformSample_comp_of_bijective {f : α → β} (hf : Function.Bijective f)
    (p : β → Prop) :
    Pr{let x ← $ᵗ α}[p (f x)] = Pr{let y ← $ᵗ β}[p y] := by
  rw [← prEvent_map]
  exact (map_uniformSample_evalDistEq_of_bijective hf).prEvent_eq p

/-- Transport a uniform event along an equivalence of sample spaces. -/
theorem prEvent_uniformSample_equiv (e : α ≃ β) (p : β → Prop) :
    Pr{let x ← $ᵗ α}[p (e x)] = Pr{let y ← $ᵗ β}[p y] :=
  prEvent_uniformSample_comp_of_bijective e.bijective p

/-- Two independent uniform draws combined by a bijection are one uniform draw. -/
theorem prEvent_uniformSample_pair_of_bijective [SampleableType γ] {g : α → β → γ}
    (hg : Function.Bijective (Function.uncurry g)) (p : γ → Prop) :
    Pr{let x ← $ᵗ α; let y ← $ᵗ β}[p (g x y)] = Pr{let z ← $ᵗ γ}[p z] := by
  calc Pr{let x ← $ᵗ α; let y ← $ᵗ β}[p (g x y)]
      = Pr{let xy ← (do let x ← $ᵗ α; let y ← $ᵗ β; return (x, y))}[
          p (Function.uncurry g xy)] := by
        simp only [prEvent_norm, Function.uncurry_apply_pair]
    _ = Pr{let z ← $ᵗ γ}[p z] := by
        rw [← prEvent_map]
        refine (evalDistEq_iff_evalDist_eq.mpr ?_).prEvent_eq p
        let : MeasurableSpace α := ⊤
        let : MeasurableSpace β := ⊤
        let : MeasurableSpace γ := ⊤
        rw [evalDist_map_of_discrete, evalDist_pair, evalDist_uniformSample,
          evalDist_uniformSample, evalDist_uniformSample, ← uniformOn_univ_prod]
        exact map_uniformOn_univ_of_bijective Measurable.of_discrete hg

/-- Combining two independent uniform samples by a bijection gives the uniform distribution
on the target sample space. -/
theorem evalDistEq_uniformSample_pair_of_bijective [SampleableType γ] {f : α → β → γ}
    (hf : Function.Bijective (Function.uncurry f)) :
    (do let a ← $ᵗ α; let b ← $ᵗ β; pure (f a b)) =ᵈ ($ᵗ γ : ProbComp γ) := by
  apply EvalDistEq.of_forall_prEvent_eq
  intro p
  simpa only [prEvent_norm] using prEvent_uniformSample_pair_of_bijective hf p

/-- Two independent uniform tables, zipped, are a uniform table of pairs. -/
theorem evalDistEq_uniformSample_pi_prod {ι : Type} [Fintype ι] :
    (do let a ← $ᵗ (ι → α); let b ← $ᵗ (ι → α); return fun i => (a i, b i)) =ᵈ
      ($ᵗ (ι → α × α) : ProbComp _) := by
  apply evalDistEq_uniformSample_pair_of_bijective
  constructor
  · intro ⟨a, b⟩ ⟨c, d⟩ h
    exact Prod.ext (funext fun i => congrArg Prod.fst (congrFun h i))
      (funext fun i => congrArg Prod.snd (congrFun h i))
  · intro ρ
    exact ⟨(fun i => (ρ i).1, fun i => (ρ i).2), rfl⟩

/-- A uniform draw from a product is two independent uniform draws. -/
theorem prEvent_uniformSample_prod (p : α × β → Prop) :
    Pr{let z ← $ᵗ (α × β)}[p z] = Pr{let x ← $ᵗ α; let y ← $ᵗ β}[p (x, y)] :=
  (prEvent_uniformSample_pair_of_bijective (g := Prod.mk) Function.bijective_id p).symm

/-- A uniform bound after fixing the first coordinate bounds an event of a uniform product. -/
theorem prEvent_uniformSample_prod_le_of_forall_fst (p : α × β → Prop) {ε : ℝ≥0∞}
    (h : ∀ x, Pr{let y ← $ᵗ β}[p (x, y)] ≤ ε) :
    Pr{let z ← $ᵗ (α × β)}[p z] ≤ ε := by
  rw [prEvent_uniformSample_prod]
  simpa only [prEvent_norm] using
    prEvent_bind_le_of_forall_le ($ᵗ α)
      (fun x => do let y ← $ᵗ β; return (x, y)) p
      (fun x => by simpa only [prEvent_norm] using h x)

/-- A uniform bound after fixing the second coordinate bounds an event of a uniform product. -/
theorem prEvent_uniformSample_prod_le_of_forall_snd (p : α × β → Prop) {ε : ℝ≥0∞}
    (h : ∀ y, Pr{let x ← $ᵗ α}[p (x, y)] ≤ ε) :
    Pr{let z ← $ᵗ (α × β)}[p z] ≤ ε := by
  rw [← prEvent_uniformSample_pair_of_bijective
    (g := fun y x => (x, y)) (Equiv.prodComm β α).bijective]
  simpa only [prEvent_norm] using
    prEvent_bind_le_of_forall_le ($ᵗ β)
      (fun y => do let x ← $ᵗ α; return (x, y)) p
      (fun y => by simpa only [prEvent_norm] using h y)

/-- The first coordinate of a uniform product draw is a uniform draw. -/
theorem prEvent_uniformSample_fst (p : α → Prop) :
    Pr{let z ← $ᵗ (α × β)}[p z.1] = Pr{let x ← $ᵗ α}[p x] := by
  rw [prEvent_uniformSample_prod]
  have h := prEvent_bind_bind_and ($ᵗ α) ($ᵗ β) p (fun _ ↦ True)
  simp only [and_true] at h
  rw [h, (prEvent_uniformSample_eq_one_iff (fun _ ↦ True)).mpr (fun _ ↦ trivial), mul_one]

/-- A uniform vector of length `N + 1` is a uniform head followed by an independent uniform
vector of length `N`. -/
theorem evalDistEq_uniformSample_vector_succ (N : ℕ) :
    ($ᵗ (List.Vector α (N + 1)) : ProbComp _) =ᵈ
      (do let a ← $ᵗ α; let rest ← $ᵗ (List.Vector α N); pure (a ::ᵥ rest)) := by
  refine evalDistEq_iff_evalDist_eq.mpr ?_
  let : MeasurableSpace (List.Vector α (N + 1)) := ⊤
  have hbij : Function.Bijective
      (Function.uncurry fun (a : α) (rest : List.Vector α N) => a ::ᵥ rest) :=
    ⟨fun ⟨a, v⟩ ⟨b, w⟩ h => by
      have h₁ := congrArg List.Vector.head h
      have h₂ := congrArg List.Vector.tail h
      simp only [Function.uncurry_apply_pair, List.Vector.head_cons,
        List.Vector.tail_cons] at h₁ h₂
      rw [h₁, h₂],
      fun v => ⟨(v.head, v.tail), List.Vector.cons_head_tail v⟩⟩
  refine Measure.ext fun A _ => ?_
  change 𝒟[_] {x | x ∈ A} = 𝒟[_] {x | x ∈ A}
  rw [← prEvent_eq_evalDist_of_discrete,
    ← prEvent_eq_evalDist_of_discrete,
    ← prEvent_uniformSample_pair_of_bijective hbij (· ∈ A)]
  simp only [prEvent_norm]

/-- A continuation of the first coordinate of a uniform pair has the output measure of the same
continuation of a uniform first coordinate. -/
theorem evalDist_uniformSample_prod_bind_fst {δ : Type} [MeasurableSpace δ]
    (f : α → ProbComp δ) :
    𝒟[(do let p ← $ᵗ (α × β); f p.1)] = 𝒟[(do let a ← $ᵗ α; f a)] := by
  rw [SampleableType.uniformSample_prod_eq_bind]
  simp only [bind_assoc, pure_bind]
  exact evalDist_bind_congr _ _ _ fun a => OracleComp.evalDist_bind_const _ _

/-- A uniform draw of a successor-indexed tuple is a uniform tuple followed by a uniform last
entry. -/
theorem prEvent_uniformSample_finSnoc {n : ℕ} (p : (_root_.Fin (n + 1) → α) → Prop) :
    Pr{let v ← $ᵗ (_root_.Fin (n + 1) → α)}[p v] =
      Pr{let w ← $ᵗ (_root_.Fin n → α); let x ← $ᵗ α}[p (Fin.snoc w x)] := by
  refine (prEvent_uniformSample_pair_of_bijective (g := fun w x ↦ Fin.snoc w x) ?_ p).symm
  refine ⟨fun a b hab ↦ ?_, fun v ↦ ⟨(Fin.init v, v (Fin.last n)), Fin.snoc_init_self v⟩⟩
  obtain ⟨w₁, x₁⟩ := a
  obtain ⟨w₂, x₂⟩ := b
  simp only [Function.uncurry_apply_pair] at hab
  have hw : w₁ = w₂ := by simpa using congrArg Fin.init hab
  have hx : x₁ = x₂ := by simpa using congrArg (fun v ↦ v (Fin.last n)) hab
  rw [hw, hx]

/-- If a successor tuple event is conditionally bounded after every prefix outside a bad-prefix
event, its probability is at most the bad-prefix probability plus the conditional bound. -/
theorem prEvent_uniformSample_finSnoc_le_add {n : ℕ}
    (event : (_root_.Fin (n + 1) → α) → Prop)
    (bad : (_root_.Fin n → α) → Prop) {ε : ℝ≥0∞}
    (h : ∀ y, ¬ bad y → Pr{let x ← $ᵗ α}[event (Fin.snoc y x)] ≤ ε) :
    Pr{let z ← $ᵗ (_root_.Fin (n + 1) → α)}[event z] ≤
      Pr{let y ← $ᵗ (_root_.Fin n → α)}[bad y] + ε := by
  rw [prEvent_uniformSample_finSnoc]
  simpa only [prEvent_norm] using
    prEvent_bind_le_prEvent_add ($ᵗ (_root_.Fin n → α))
      (fun y => do let x ← $ᵗ α; return Fin.snoc y x) bad event
      (fun y hy => by simpa only [prEvent_norm] using h y hy)

/-- If every value of `α` splits by `e` into a component in `β` and a tail in `γ`, a uniform
draw of `β` joined by `e.symm` to the tail of an independent uniform draw of `α` is a uniform
draw of `α` whose `β` component is the first draw. -/
theorem evalDist_uniformSample_bind_equiv_symm [SampleableType γ] {δ : Type} [MeasurableSpace δ]
    (e : α ≃ β × γ) (f : β → α → ProbComp δ) :
    𝒟[do let r ← $ᵗ β; let p ← $ᵗ α; f r (e.symm (r, (e p).2))] =
      𝒟[do let w ← $ᵗ α; f (e w).1 w] := by
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSpace (β × γ) := ⊤
  have he : ∀ g : β × γ → ProbComp δ, 𝒟[$ᵗ α >>= fun w ↦ g (e w)] = 𝒟[$ᵗ (β × γ) >>= g] :=
    fun g ↦ evalDist_bind_bijective_uniform_cross _ _ evalDist_uniformSample
      evalDist_uniformSample e e.bijective g
  calc _ = 𝒟[$ᵗ β >>= fun r ↦ $ᵗ (β × γ) >>= fun v ↦ f r (e.symm (r, v.2))] :=
        evalDist_bind_congr _ _ _ fun r ↦ he fun v ↦ f r (e.symm (r, v.2))
    _ = 𝒟[$ᵗ β >>= fun r ↦ $ᵗ γ >>= fun τ ↦ f r (e.symm (r, τ))] :=
        evalDist_bind_congr _ _ _ fun r ↦ by
          simp only [uniformSample_prod_eq_bind, bind_assoc, pure_bind]
          exact OracleComp.evalDist_bind_const _ _
    _ = 𝒟[$ᵗ (β × γ) >>= fun v ↦ f v.1 (e.symm v)] := by
        simp [uniformSample_prod_eq_bind]
    _ = _ := by
        rw [← he]
        simp

end transport

/-! ## Splitting a uniform vector or bit vector -/

section split

/-- A uniform vector of length `m + n` is a uniform vector of length `m` followed by an independent
uniform vector of length `n`.

This adapts evalDistEq_uniformSample_vector_split in Google DeepMind's code-verification
repository at `808b4b7` (`Computational/Proofs/GameHop/Rnd.lean`). That lemma states the split
direction, through an equivalence `List.Vector α (m + n) ≃ List.Vector α m × List.Vector α n`. -/
theorem evalDistEq_uniformSample_vector_append {α : Type} (m n : ℕ)
    [SampleableType (List.Vector α m)] [SampleableType (List.Vector α n)]
    [SampleableType (List.Vector α (m + n))] :
    ($ᵗ (List.Vector α (m + n)) : ProbComp _) =ᵈ
      (do let v ← $ᵗ (List.Vector α m); let w ← $ᵗ (List.Vector α n); pure (v ++ w)) := by
  refine (evalDistEq_uniformSample_pair_of_bijective (f := fun v w => v ++ w) ⟨?_, ?_⟩).symm
  · rintro ⟨v, w⟩ ⟨v', w'⟩ h
    have h' := congrArg List.Vector.toList h
    simp only [Function.uncurry_apply_pair, List.Vector.toList_append] at h'
    obtain ⟨hv, hw⟩ := List.append_inj h' (by simp)
    exact Prod.ext (List.Vector.eq _ _ hv) (List.Vector.eq _ _ hw)
  · intro u
    refine ⟨(⟨u.toList.take m, by simp⟩, ⟨u.toList.drop m, by simp⟩), List.Vector.eq _ _ ?_⟩
    exact (List.Vector.toList_append _ _).trans (List.take_append_drop m u.toList)

/-- A uniform bit vector of width `m + n` is a uniform high part of width `m` appended to an
independent uniform low part of width `n`.

This adapts evalDistEq_uniformSample_bitVec_split in Google DeepMind's code-verification
repository at `808b4b7` (`Computational/Proofs/GameHop/Rnd.lean`). That lemma states the split
direction, through an equivalence `BitVec (m + n) ≃ BitVec m × BitVec n`. -/
theorem evalDistEq_uniformSample_bitVec_append (m n : ℕ)
    [SampleableType (BitVec m)] [SampleableType (BitVec n)] [SampleableType (BitVec (m + n))] :
    ($ᵗ BitVec (m + n) : ProbComp _) =ᵈ
      (do let x ← $ᵗ BitVec m; let y ← $ᵗ BitVec n; pure (x ++ y)) := by
  refine (evalDistEq_uniformSample_pair_of_bijective (f := fun x y => x ++ y) ⟨?_, ?_⟩).symm
  · rintro ⟨x, y⟩ ⟨x', y'⟩ h
    have hx := congrArg (BitVec.extractLsb' n m) h
    have hy := congrArg (BitVec.extractLsb' 0 n) h
    simp only [Function.uncurry_apply_pair, BitVec.extractLsb'_append_eq_left,
      BitVec.extractLsb'_append_eq_right] at hx hy
    exact Prod.ext hx hy
  · exact fun u => ⟨(u.extractLsb' n m, u.extractLsb' 0 n), BitVec.extractLsb'_append_extractLsb'⟩

end split

/-! ## Overwriting coordinates of a uniform table

A uniform draw of a dependent table `∀ d, R d` over a finite index type is unchanged in
distribution when some of its coordinates are overwritten with independent uniform values
(`evalDist_bind_bind_update_map_dependent`). The lemmas here overwrite coordinates of the table in
a uniform pair of a value and a table, with the overwriting values drawn before and after the
pair. They are the couplings by which a reduction that receives some coordinates from its game and
draws the others itself presents a uniform table. -/

section update

variable {D β : Type} {R : D → Type} [DecidableEq D] [Finite D] [∀ d, SampleableType (R d)]
  [SampleableType (∀ d, R d)]

private theorem update_uniformSample_evalDistEq (t : D) :
    (do
        let u ← $ᵗ (R t)
        let g ← $ᵗ (∀ d, R d)
        pure (Function.update g t u) : ProbComp (∀ d, R d)) =ᵈ
      ($ᵗ (∀ d, R d) : ProbComp (∀ d, R d)) := EvalDistEq.of_forall_prEvent_eq fun p => by
  let : ∀ d, MeasurableSpace (R d) := fun _ => ⊤
  have h := evalDist_bind_bind_update_map_dependent t ($ᵗ (R t)) ($ᵗ (∀ d, R d))
    evalDist_uniformSample evalDist_uniformSample p
  simpa only [prEvent_norm, evalDist_singleton_true] using
    congrArg (fun μ : Measure Prop => μ {True}) h

private theorem update_update_uniformSample_evalDistEq (t₀ t₁ : D) :
    (do
        let g ← $ᵗ (∀ d, R d)
        let u₀ ← $ᵗ (R t₀)
        let u₁ ← $ᵗ (R t₁)
        pure (Function.update (Function.update g t₀ u₀) t₁ u₁) : ProbComp (∀ d, R d)) =ᵈ
      ($ᵗ (∀ d, R d) : ProbComp (∀ d, R d)) :=
  calc (do
          let g ← $ᵗ (∀ d, R d)
          let u₀ ← $ᵗ (R t₀)
          let u₁ ← $ᵗ (R t₁)
          pure (Function.update (Function.update g t₀ u₀) t₁ u₁) : ProbComp (∀ d, R d))
      =ᵈ (do
          let u₀ ← $ᵗ (R t₀)
          let g ← $ᵗ (∀ d, R d)
          let u₁ ← $ᵗ (R t₁)
          pure (Function.update (Function.update g t₀ u₀) t₁ u₁) : ProbComp (∀ d, R d)) :=
        OracleComp.EvalDistEq.bind_bind_swap _ _ _
    _ = (do
          let g ← (do
            let u₀ ← $ᵗ (R t₀)
            let g ← $ᵗ (∀ d, R d)
            pure (Function.update g t₀ u₀))
          let u₁ ← $ᵗ (R t₁)
          pure (Function.update g t₁ u₁) : ProbComp (∀ d, R d)) := by
        simp only [bind_assoc, pure_bind]
    _ =ᵈ (do
          let g ← $ᵗ (∀ d, R d)
          let u₁ ← $ᵗ (R t₁)
          pure (Function.update g t₁ u₁) : ProbComp (∀ d, R d)) :=
        (update_uniformSample_evalDistEq t₀).bind_left _
    _ =ᵈ (do
          let u₁ ← $ᵗ (R t₁)
          let g ← $ᵗ (∀ d, R d)
          pure (Function.update g t₁ u₁) : ProbComp (∀ d, R d)) :=
        OracleComp.EvalDistEq.bind_bind_swap _ _ _
    _ =ᵈ ($ᵗ (∀ d, R d) : ProbComp (∀ d, R d)) := update_uniformSample_evalDistEq t₁

/-- Overwriting a coordinate of the table in a uniform pair of a value and a dependent table with
an independent uniform value, drawn before the pair, leaves the pair uniform. -/
theorem prEvent_uniformSample_prod_update [SampleableType β] (t : D)
    (p : β × (∀ d, R d) → Prop) :
    Pr{let u ← $ᵗ (R t); let x ← $ᵗ (β × ∀ d, R d)}[p (x.1, Function.update x.2 t u)] =
      Pr{let x ← $ᵗ (β × ∀ d, R d)}[p x] := by
  have h : (do
        let u ← $ᵗ (R t)
        let x ← $ᵗ (β × ∀ d, R d)
        pure (x.1, Function.update x.2 t u) : ProbComp (β × ∀ d, R d)) =ᵈ
      ($ᵗ (β × ∀ d, R d) : ProbComp (β × ∀ d, R d)) :=
    calc (do
            let u ← $ᵗ (R t)
            let x ← $ᵗ (β × ∀ d, R d)
            pure (x.1, Function.update x.2 t u) : ProbComp (β × ∀ d, R d))
        = (do
            let u ← $ᵗ (R t)
            let b ← $ᵗ β
            let g ← $ᵗ (∀ d, R d)
            pure (b, Function.update g t u) : ProbComp (β × ∀ d, R d)) := by
          simp [uniformSample_prod_eq_bind]
      _ =ᵈ (do
            let b ← $ᵗ β
            let u ← $ᵗ (R t)
            let g ← $ᵗ (∀ d, R d)
            pure (b, Function.update g t u) : ProbComp (β × ∀ d, R d)) :=
          OracleComp.EvalDistEq.bind_bind_swap _ _ _
      _ = (do
            let b ← $ᵗ β
            Prod.mk b <$> (do
              let u ← $ᵗ (R t)
              let g ← $ᵗ (∀ d, R d)
              pure (Function.update g t u)) : ProbComp (β × ∀ d, R d)) := by
          simp [map_eq_bind_pure_comp, bind_assoc]
      _ =ᵈ (do
            let b ← $ᵗ β
            Prod.mk b <$> ($ᵗ (∀ d, R d) : ProbComp (∀ d, R d)) : ProbComp (β × ∀ d, R d)) :=
          EvalDistEq.bind_right _ fun _ => (update_uniformSample_evalDistEq t).map _
      _ = ($ᵗ (β × ∀ d, R d) : ProbComp (β × ∀ d, R d)) := by
          simp [uniformSample_prod_eq_bind, map_eq_bind_pure_comp]
  simpa only [prEvent_norm] using h.prEvent_eq p

/-- Overwriting two coordinates of the table in a uniform pair of a value and a dependent table
with independent uniform values, the first drawn before the pair and the second after, leaves the
pair uniform. -/
theorem prEvent_uniformSample_prod_update_update [SampleableType β] (t₀ t₁ : D)
    (p : β × (∀ d, R d) → Prop) :
    Pr{let u₀ ← $ᵗ (R t₀); let x ← $ᵗ (β × ∀ d, R d); let u₁ ← $ᵗ (R t₁)}[
        p (x.1, Function.update (Function.update x.2 t₀ u₀) t₁ u₁)] =
      Pr{let x ← $ᵗ (β × ∀ d, R d)}[p x] := by
  have h : (do
        let u₀ ← $ᵗ (R t₀)
        let x ← $ᵗ (β × ∀ d, R d)
        let u₁ ← $ᵗ (R t₁)
        pure (x.1, Function.update (Function.update x.2 t₀ u₀) t₁ u₁) :
        ProbComp (β × ∀ d, R d)) =ᵈ ($ᵗ (β × ∀ d, R d) : ProbComp (β × ∀ d, R d)) :=
    calc (do
            let u₀ ← $ᵗ (R t₀)
            let x ← $ᵗ (β × ∀ d, R d)
            let u₁ ← $ᵗ (R t₁)
            pure (x.1, Function.update (Function.update x.2 t₀ u₀) t₁ u₁) :
            ProbComp (β × ∀ d, R d))
        =ᵈ (do
            let x ← $ᵗ (β × ∀ d, R d)
            let u₀ ← $ᵗ (R t₀)
            let u₁ ← $ᵗ (R t₁)
            pure (x.1, Function.update (Function.update x.2 t₀ u₀) t₁ u₁) :
            ProbComp (β × ∀ d, R d)) :=
          OracleComp.EvalDistEq.bind_bind_swap _ _ _
      _ = (do
            let b ← $ᵗ β
            Prod.mk b <$> (do
              let g ← $ᵗ (∀ d, R d)
              let u₀ ← $ᵗ (R t₀)
              let u₁ ← $ᵗ (R t₁)
              pure (Function.update (Function.update g t₀ u₀) t₁ u₁)) :
            ProbComp (β × ∀ d, R d)) := by
          simp [uniformSample_prod_eq_bind, bind_assoc, map_eq_bind_pure_comp]
      _ =ᵈ (do
            let b ← $ᵗ β
            Prod.mk b <$> ($ᵗ (∀ d, R d) : ProbComp (∀ d, R d)) : ProbComp (β × ∀ d, R d)) :=
          EvalDistEq.bind_right _ fun _ => (update_update_uniformSample_evalDistEq t₀ t₁).map _
      _ = ($ᵗ (β × ∀ d, R d) : ProbComp (β × ∀ d, R d)) := by
          simp [uniformSample_prod_eq_bind, map_eq_bind_pure_comp]
  simpa only [prEvent_norm] using h.prEvent_eq p

end update

/-- Two injections of a uniform sample space give the same distribution to any continuation that
ignores its argument outside a set both of them cover. A permutation of the sample space matches
the two injections on the preimages of `S` (`Equiv.extendSubtype`), and permuting preserves the
uniform distribution (`map_uniformSample_evalDistEq_of_bijective`). -/
theorem uniformSample_bind_evalDistEq_of_cover {α β γ : Type} [SampleableType α]
    {f₁ f₂ : α → β} (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂)
    {S : Set β} (hS₁ : S ⊆ Set.range f₁) (hS₂ : S ⊆ Set.range f₂)
    (k : β → ProbComp γ) (d : ProbComp γ) (hk : ∀ b ∉ S, k b = d) :
    (do let a ← $ᵗ α; k (f₁ a)) =ᵈ (do let a ← $ᵗ α; k (f₂ a)) := by
  classical
  let e : ∀ f : α → β, Function.Injective f → S ⊆ Set.range f → {a // f a ∈ S} ≃ S :=
    fun f hf hS => Equiv.ofBijective (fun a => ⟨f a.1, a.2⟩)
      ⟨fun a b h => Subtype.ext (hf (congrArg Subtype.val h)), fun b => by
        obtain ⟨a, ha⟩ := hS b.2
        exact ⟨⟨a, ha ▸ b.2⟩, Subtype.ext ha⟩⟩
  let e' : {a // f₁ a ∈ S} ≃ {a // f₂ a ∈ S} := (e f₁ hf₁ hS₁).trans (e f₂ hf₂ hS₂).symm
  have hσ : ∀ a, k (f₁ a) = k (f₂ (e'.extendSubtype a)) := fun a => by
    by_cases ha : f₁ a ∈ S
    · rw [Equiv.extendSubtype_apply_of_mem _ a ha]
      exact congrArg k (congrArg Subtype.val ((e f₂ hf₂ hS₂).apply_symm_apply
        (e f₁ hf₁ hS₁ ⟨a, ha⟩))).symm
    · have ha' : f₂ (e'.extendSubtype a) ∉ S := e'.extendSubtype_not_mem a ha
      rw [hk _ ha, hk _ ha']
  simp_rw [hσ]
  simpa only [bind_map_left] using
    (map_uniformSample_evalDistEq_of_bijective e'.extendSubtype.bijective).bind_left
      fun a => k (f₂ a)

/-! ## Independence of the chosen sampler -/

section samplerIrrelevance

variable {α : Type}

/-- Every uniform sampler of a type denotes the same measure. -/
theorem evalDist_uniformSample_inst_irrel (i₁ i₂ : SampleableType α)
    [MeasurableSpace α] [MeasurableSingletonClass α] :
    𝒟[@uniformSample α i₁] = 𝒟[@uniformSample α i₂] := by
  rw [@evalDist_uniformSample α i₁, @evalDist_uniformSample α i₂]

/-- Every uniform sampler of a type assigns the same probability to every event. -/
theorem prEvent_uniformSample_inst_irrel (i₁ i₂ : SampleableType α) (p : α → Prop) :
    Pr{let x ← @uniformSample α i₁}[p x] = Pr{let x ← @uniformSample α i₂}[p x] := by
  let : MeasurableSpace α := ⊤
  rw [prEvent_eq_evalDist_of_discrete, prEvent_eq_evalDist_of_discrete,
    evalDist_uniformSample_inst_irrel]

/-- Transporting a uniform sample along an equality of types gives a uniform sample. -/
theorem prEvent_map_cast_uniformSample {β : Type} [iα : SampleableType α] [iβ : SampleableType β]
    (h : α = β) (p : β → Prop) :
    Pr{let x ← cast h <$> ($ᵗ α)}[p x] = Pr{let x ← $ᵗ β}[p x] := by
  subst h
  rw [show (cast rfl : α → α) = id from rfl, id_map]
  exact prEvent_uniformSample_inst_irrel iα iβ p

end samplerIrrelevance

end SampleableType

namespace ProbComp

open OracleComp OracleSpec ENNReal

/-- Complementing a fair hidden bit does not change the measure of any subsequent computation. -/
theorem evalDist_bind_not_uniformBool {α : Type} [MeasurableSpace α]
    (f : Bool → ProbComp α) :
    𝒟[do let b ← ($ᵗ Bool); f (!b)] = 𝒟[do let b ← ($ᵗ Bool); f b] :=
  evalDist_bind_bijective_of_uniform ($ᵗ Bool : ProbComp Bool)
    SampleableType.evalDist_uniformSample Bool.not Bool.not_bijective f

/-- Branching on a fair bit between `x` and `y` gives every measurable event the average of its
masses under `x` and `y`.

This adapts evalDist_uniformBool_ite_true in Google DeepMind's code-verification repository at
`808b4b7` (`Computational/Proofs/GameHop/Rnd.lean`), stated there for the event `{true}` of
`Bool`-valued branches. -/
theorem evalDist_uniformBool_ite_apply {α : Type} [MeasurableSpace α]
    (x y : ProbComp α) {s : Set α} (hs : MeasurableSet s) :
    𝒟[do let b ← ($ᵗ Bool); if b then x else y] s = (𝒟[x] s + 𝒟[y] s) / 2 := by
  rw [evalDist_bind_of_discrete, Measure.bind_apply hs Measurable.of_discrete.aemeasurable,
    lintegral_fintype, Fintype.sum_bool, SampleableType.evalDist_uniformSample,
    uniformOn_univ_apply_singleton, uniformOn_univ_apply_singleton, Fintype.card_bool]
  simp [div_eq_mul_inv, add_mul]

/-- A fair hidden bit is guessed with probability one half when the guess distribution does not
depend on that bit. -/
theorem evalDist_decide_eq_uniformBool_half
    (f : Bool → ProbComp Bool) (heq : 𝒟[f true] = 𝒟[f false]) :
    𝒟[do let b ← ($ᵗ Bool); let b' ← f b; return decide (b = b')] {true} = 1 / 2 := by
  have hinner (b : Bool) :
      𝒟[do let b' ← f b; return decide (b = b')] {true} = 𝒟[f b] {b} := by
    rw [← prEvent_eq_evalDist_decide (mx := f b) (p := fun b' => b = b'),
      prEvent_eq_evalDist_of_discrete]
    congr 1
    ext x
    simp [eq_comm]
  change 𝒟[($ᵗ Bool : ProbComp Bool) >>= fun b => do
    let b' ← f b
    return decide (b = b')] {true} = _
  rw [evalDist_bind_of_discrete,
    Measure.bind_apply (measurableSet_singleton true) (Measurable.of_discrete).aemeasurable]
  simp_rw [hinner]
  rw [lintegral_fintype, Fintype.sum_bool, heq]
  have hbool : 𝒟[($ᵗ Bool : ProbComp Bool)] = uniformOn Set.univ :=
    SampleableType.evalDist_uniformSample
  rw [hbool]
  simp only [uniformOn_univ_apply_singleton, Fintype.card_bool]
  have hmass : 𝒟[f false] {true} + 𝒟[f false] {false} = 1 := by
    have hprob : 𝒟[f false] Set.univ = 1 :=
      OracleComp.evalDist_apply_univ_eq_one (f false)
    have hset : (Set.univ : Set Bool) = {true} ∪ {false} := by
      ext b
      cases b <;> simp
    rw [hset, measure_union (by simp) (measurableSet_singleton false)] at hprob
    exact hprob
  rw [← add_mul, hmass]
  norm_num

end ProbComp

namespace uniformSampleImpl

open OracleSpec OracleComp

variable {ι : Type*} {spec : OracleSpec ι} [∀ t, SampleableType (spec.Range t)]
  [OracleSpec.UniformAnswerMeasure spec]

/-- Answering every query with the canonical uniform sampler preserves the output measure of every
computation under uniform oracle semantics. -/
theorem evalDist_simulateQ {α : Type} [MeasurableSpace α] (oa : OracleComp spec α) :
    𝒟[simulateQ uniformSampleImpl oa] = 𝒟[oa] :=
  evalDist_simulateQ_eq_of_forall _ (fun t ↦ by
    let : MeasurableSpace (spec.Range t) := ⊤
    rw [uniformSampleImpl_apply, SampleableType.evalDist_uniformSample,
      OracleSpec.AnswerMeasure.toMeasure_eq_uniformOn]) oa

/-- Answering every query with the canonical uniform sampler gives a probabilistic computation
equal in distribution to the oracle computation. -/
theorem evalDistEq_simulateQ {α : Type} (oa : OracleComp spec α) :
    simulateQ uniformSampleImpl oa =ᵈ oa :=
  letI : MeasurableSpace α := ⊤
  EvalDistEq.of_evalDist_eq (evalDist_simulateQ oa)

end uniformSampleImpl

namespace OracleComp

/-- A uniform draw, transported along an equality of types, is uniform. -/
lemma evalDist_cast_uniformSample {X Y : Type} [SampleableType X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (h : X = Y) :
    𝒟[cast h <$> ($ᵗ X)] = ProbabilityTheory.uniformOn Set.univ := by
  subst h
  exact (congrArg (fun mx => 𝒟[mx]) (id_map _)).trans SampleableType.evalDist_uniformSample

end OracleComp
