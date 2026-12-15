/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: VCVio Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# In-trees of a uniformly random function (Lemma B of §7.8)

For `F : Cap → Cap` and `c : Cap`, the depth-`L` in-tree `inTreeOf F L c` is the set of points
that reach `c` within `L` applications of `F`. For `F` uniform on `Cap → Cap` (the capacity map of
a uniform function on a duplex state, `capMap` in `DuplexSplit.lean`) its size has an exponential
tail, with no assumption on `|Cap|`:

* `Quantum.inTree_tail_target` (**Lemma B**): for `L ≥ 1`, the fraction of `F` having some
  depth-`L` in-tree with more than `M` elements is at most
  `2 L |Cap| exp (-(M - 1) / (L (2 L + 1)))`.

The proof (Aria Naraghi, *Post-quantum soundness of leanVM*, draft v0.10, §7.8, Lemma B) explores
the in-tree backwards, layer by layer, and bounds exponential moments of the layer sizes:

* **B1** (`Quantum.InTree.iterate_expm1_le`): with `u₀ = 1/(2L)` and `u_{i+1} = exp u_i - 1`, one
  has `u_j ≤ 1/L` for `j ≤ L`, since `exp u - 1 ≤ u + u²` for `u ≤ 1` gives
  `1/u_{i+1} ≥ 1/u_i - 1`.
* **B2** (`Quantum.InTree.mgf_bound`): the exploration is a process on states `(B, Q, G)`: the
  unexplored points `B`, the pool `Q` of values that they still range over uniformly, and the
  frontier `G`. Summing over the functions of any box `∏ C y` with `C y = Q` on `B`, the
  `i`-step frontier satisfies `Σ (1+u)^{|G_i|} ≤ (1 + expm1^[i] u)^{|G|}` times the number of
  functions. The step splits the box by the next frontier `G'`; each part is again a box, so no
  conditional-expectation machinery is needed. The binomial theorem gives the moment of the next
  frontier, which is at most `exp ((s-1)|G|)` since `|B| ≤ |Q|`.
* **B3** (`Quantum.InTree.tail_bound`): the layers cover the in-tree
  (`Quantum.InTree.card_inTreeOf_le`), Markov's inequality applies to the moment bound at
  `s = 1 + 1/(2L)`, and a union over the layer `1 ≤ j ≤ L` and the point `c` finishes.

## References

* Aria Naraghi, *Post-quantum soundness of leanVM*, draft v0.10, §7.8
  (`https://github.com/aryaethn/leanvm-pq-soundness`).
-/

public section

open Finset

namespace Quantum

open Classical in
/-- The depth-`L` in-tree of `c` under a map `F : Cap → Cap`: the points that reach `c` within `L`
applications of `F`. -/
@[expose]
noncomputable def inTreeOf {Cap : Type} [Fintype Cap] (F : Cap → Cap) (L : ℕ) (c : Cap) :
    Finset Cap :=
  Finset.univ.filter fun c' ↦ ∃ a ≤ L, F^[a] c' = c

theorem mem_inTreeOf_iff {Cap : Type} [Fintype Cap] (F : Cap → Cap) (L : ℕ) (c c' : Cap) :
    c' ∈ inTreeOf F L c ↔ ∃ a ≤ L, F^[a] c' = c := by
  simp [inTreeOf]

namespace InTree

/-- `u ↦ exp u - 1`, whose iterates `u_j` appear in the moment bound. -/
noncomputable def expm1 (u : ℝ) : ℝ := Real.exp u - 1

/-! ## B1: the analytic iteration -/

theorem expm1_le {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : expm1 u ≤ u + u ^ 2 := by
  have h := Real.abs_exp_sub_one_sub_id_le (x := u) (by rw [abs_of_nonneg h0]; exact h1)
  have := (abs_le.mp h).2
  unfold expm1; linarith

theorem expm1_pos {u : ℝ} (h : 0 < u) : 0 < expm1 u := by
  unfold expm1; have := Real.add_one_lt_exp h.ne'; linarith

/-- **B1.** For `L ≥ 1` the iteration `u₀ = 1/(2L)`, `u_{i+1} = exp u_i - 1` stays below `1/L`
up to step `L`. -/
theorem iterate_expm1_le {L : ℕ} (hL : 1 ≤ L) {j : ℕ} (hj : j ≤ L) :
    expm1^[j] (1 / (2 * (L : ℝ))) ≤ 1 / L := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have key : ∀ j : ℕ, j ≤ L → 0 < expm1^[j] (1 / (2 * (L : ℝ))) ∧
      2 * (L : ℝ) - j ≤ 1 / expm1^[j] (1 / (2 * (L : ℝ))) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨by simp [hLpos], ?_⟩
      simp
    | succ j ih =>
      intro hj
      obtain ⟨hpos, hinv⟩ := ih (by omega)
      set u := expm1^[j] (1 / (2 * (L : ℝ))) with hu
      have hjL : (j : ℝ) + 1 ≤ L := by exact_mod_cast hj
      have hu1 : u ≤ 1 := by
        have h1 : 2 * (L : ℝ) - j ≤ 1 / u := hinv
        rw [le_div_iff₀ hpos] at h1
        nlinarith
      rw [Function.iterate_succ_apply']
      refine ⟨expm1_pos hpos, ?_⟩
      have hle := expm1_le hpos.le hu1
      have hp := expm1_pos hpos
      have hstep : 1 / u - 1 ≤ 1 / expm1 u := by
        have h1 : 1 / (u + u ^ 2) ≤ 1 / expm1 u := one_div_le_one_div_of_le hp hle
        have h2 : 1 / u - 1 ≤ 1 / (u + u ^ 2) := by
          rw [div_sub_one hpos.ne', div_le_div_iff₀ hpos (by positivity)]
          nlinarith [pow_pos hpos 3]
        exact h2.trans h1
      push_cast
      linarith
  obtain ⟨hpos, hinv⟩ := key j hj
  rw [le_div_iff₀ hLpos]
  have h1 : 2 * (L : ℝ) - j ≤ 1 / expm1^[j] (1 / (2 * (L : ℝ))) := hinv
  rw [le_div_iff₀ hpos] at h1
  have hjL : (j : ℝ) ≤ L := by exact_mod_cast hj
  nlinarith

/-! ## B2: the exploration process -/

variable {Cap : Type} [Fintype Cap] [DecidableEq Cap]



structure St (Cap : Type) where
  B : Finset Cap
  Q : Finset Cap
  G : Finset Cap

def St.Valid (σ : St Cap) : Prop := σ.G ⊆ σ.Q ∧ σ.B ⊆ σ.Q ∧ Disjoint σ.B σ.G

@[expose]
def step (F : Cap → Cap) (σ : St Cap) : St Cap :=
  ⟨σ.B \ σ.B.filter (fun y => F y ∈ σ.G), σ.Q \ σ.G, σ.B.filter (fun y => F y ∈ σ.G)⟩

/-- The state after `G'` is revealed. -/
@[expose]
def St.next (σ : St Cap) (G' : Finset Cap) : St Cap := ⟨σ.B \ G', σ.Q \ σ.G, G'⟩

omit [Fintype Cap] in
theorem step_eq (F : Cap → Cap) (σ : St Cap) :
    step F σ = σ.next (σ.B.filter (fun y => F y ∈ σ.G)) := rfl

omit [Fintype Cap] in
theorem St.Valid.next {σ : St Cap} (h : σ.Valid) {G' : Finset Cap} (hG' : G' ⊆ σ.B) :
    (σ.next G').Valid := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    simp only [St.next] at hy ⊢
    exact Finset.mem_sdiff.mpr ⟨h2 (hG' hy), Finset.disjoint_left.mp h3 (hG' hy)⟩
  · intro y hy
    simp only [St.next] at hy ⊢
    have hyB := (Finset.mem_sdiff.mp hy).1
    exact Finset.mem_sdiff.mpr ⟨h2 hyB, Finset.disjoint_left.mp h3 hyB⟩
  · simp only [St.next]
    exact Finset.disjoint_left.mpr fun y hy hy' => (Finset.mem_sdiff.mp hy).2 hy'

/-- The coordinate sets of the functions that reveal exactly `G'`. -/
def fiberSets (σ : St Cap) (C : Cap → Finset Cap) (G' : Finset Cap) : Cap → Finset Cap :=
  fun y => if y ∈ G' then σ.G else if y ∈ σ.B then σ.Q \ σ.G else C y

theorem fiber_eq (σ : St Cap) (hσ : σ.Valid) (C : Cap → Finset Cap) (hC : ∀ y ∈ σ.B, C y = σ.Q)
    {G' : Finset Cap} (hG' : G' ⊆ σ.B) :
    (Fintype.piFinset C).filter (fun F => σ.B.filter (fun y => F y ∈ σ.G) = G') =
      Fintype.piFinset (fiberSets σ C G') := by
  obtain ⟨hGQ, hBQ, hBG⟩ := hσ
  ext F
  simp only [Finset.mem_filter, Fintype.mem_piFinset, fiberSets]
  constructor
  · rintro ⟨hF, hfil⟩ y
    by_cases hy : y ∈ G'
    · simp only [hy, ↓reduceIte]
      have : y ∈ σ.B.filter (fun y => F y ∈ σ.G) := hfil ▸ hy
      exact (Finset.mem_filter.mp this).2
    · simp only [hy, ↓reduceIte]
      by_cases hyB : y ∈ σ.B
      · simp only [hyB, ↓reduceIte]
        refine Finset.mem_sdiff.mpr ⟨hC y hyB ▸ hF y, fun hG => hy ?_⟩
        rw [← hfil]; exact Finset.mem_filter.mpr ⟨hyB, hG⟩
      · simp only [hyB, ↓reduceIte]; exact hF y
  · intro h
    refine ⟨fun y => ?_, ?_⟩
    · have hy := h y
      by_cases hyG' : y ∈ G'
      · simp only [hyG', ↓reduceIte] at hy
        rw [hC y (hG' hyG')]; exact hGQ hy
      · simp only [hyG', ↓reduceIte] at hy
        by_cases hyB : y ∈ σ.B
        · simp only [hyB, ↓reduceIte] at hy; rw [hC y hyB]; exact (Finset.mem_sdiff.mp hy).1
        · simp only [hyB, ↓reduceIte] at hy; exact hy
    · ext y
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hyB, hyG⟩
        by_contra hyG'
        have hy := h y
        simp only [hyG', hyB, ↓reduceIte] at hy
        exact (Finset.mem_sdiff.mp hy).2 hyG
      · intro hyG'
        have hy := h y
        simp only [hyG', ↓reduceIte] at hy
        exact ⟨hG' hyG', hy⟩

theorem card_piFinset_split (C : Cap → Finset Cap) (B : Finset Cap) :
    ((Fintype.piFinset C).card : ℝ) =
      (∏ y ∈ B, ((C y).card : ℝ)) * ∏ y ∈ Bᶜ, ((C y).card : ℝ) := by
  rw [Fintype.card_piFinset, Nat.cast_prod, Finset.prod_mul_prod_compl]

theorem card_box (σ : St Cap) (C : Cap → Finset Cap) (hC : ∀ y ∈ σ.B, C y = σ.Q) :
    ((Fintype.piFinset C).card : ℝ) =
      (σ.Q.card : ℝ) ^ σ.B.card * ∏ y ∈ σ.Bᶜ, ((C y).card : ℝ) := by
  rw [card_piFinset_split C σ.B]
  congr 1
  rw [Finset.prod_congr rfl (fun y hy => by rw [hC y hy]), Finset.prod_const]

theorem card_fiber (σ : St Cap) (C : Cap → Finset Cap) {G' : Finset Cap} (hG' : G' ⊆ σ.B) :
    ((Fintype.piFinset (fiberSets σ C G')).card : ℝ) =
      (σ.G.card : ℝ) ^ G'.card * ((σ.Q \ σ.G).card : ℝ) ^ (σ.B.card - G'.card) *
        ∏ y ∈ σ.Bᶜ, ((C y).card : ℝ) := by
  rw [card_piFinset_split _ σ.B]
  have h1 : ∏ y ∈ σ.Bᶜ, (((fiberSets σ C G') y).card : ℝ) = ∏ y ∈ σ.Bᶜ, ((C y).card : ℝ) := by
    refine Finset.prod_congr rfl fun y hy => ?_
    have hyB : y ∉ σ.B := Finset.mem_compl.mp hy
    have hyG' : y ∉ G' := fun h => hyB (hG' h)
    simp [fiberSets, hyG', hyB]
  have h2 : ∏ y ∈ σ.B, (((fiberSets σ C G') y).card : ℝ) =
      ∏ y ∈ σ.B, (if y ∈ G' then (σ.G.card : ℝ) else ((σ.Q \ σ.G).card : ℝ)) := by
    refine Finset.prod_congr rfl fun y hy => ?_
    by_cases hyG' : y ∈ G' <;> simp [fiberSets, hyG', hy]
  have e1 : σ.B.filter (fun y => y ∈ G') = G' := by
    ext y; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hG' h, h⟩⟩
  have e2 : (σ.B.filter (fun y => ¬ y ∈ G')).card = σ.B.card - G'.card := by
    rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), e1]
  rw [h1, h2, Finset.prod_ite, Finset.prod_const, Finset.prod_const, e1, e2]

theorem binom_exp_bound {a g q : ℝ} {nB : ℕ} (ha : 1 ≤ a) (hg : 0 ≤ g) (hq : 0 ≤ q)
    (hnB : (nB : ℝ) ≤ g + q) :
    (a * g + q) ^ nB ≤ (g + q) ^ nB * Real.exp ((a - 1) * g) := by
  have hag : 0 ≤ (a - 1) * g := mul_nonneg (by linarith) hg
  rcases Nat.eq_zero_or_pos nB with h | h
  · subst h; simpa using Real.one_le_exp hag
  · have hQ : 0 < g + q := lt_of_lt_of_le (by exact_mod_cast h) hnB
    have h1 : a * g + q ≤ (g + q) * Real.exp ((a - 1) * g / (g + q)) := by
      have h0 := Real.add_one_le_exp ((a - 1) * g / (g + q))
      have e : a * g + q = (g + q) * ((a - 1) * g / (g + q) + 1) := by
        field_simp; ring
      rw [e]; exact mul_le_mul_of_nonneg_left h0 hQ.le
    calc (a * g + q) ^ nB ≤ ((g + q) * Real.exp ((a - 1) * g / (g + q))) ^ nB :=
          pow_le_pow_left₀ (by positivity) h1 _
      _ = (g + q) ^ nB * Real.exp ((a - 1) * g / (g + q) * nB) := by
          rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
      _ ≤ (g + q) ^ nB * Real.exp ((a - 1) * g) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          rw [div_mul_eq_mul_div, div_le_iff₀ hQ]
          nlinarith [mul_nonneg hag hq]

theorem expm1_iterate_nonneg {u : ℝ} (hu : 0 ≤ u) (i : ℕ) : 0 ≤ expm1^[i] u := by
  induction i with
  | zero => simpa using hu
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    change 0 ≤ Real.exp (expm1^[i] u) - 1
    have := Real.add_one_le_exp (expm1^[i] u)
    linarith

/-- **B2 (core).** -/
theorem mgf_bound (u : ℝ) (hu : 0 ≤ u) (i : ℕ) :
    ∀ (σ : St Cap), σ.Valid → ∀ C : Cap → Finset Cap, (∀ y ∈ σ.B, C y = σ.Q) →
      ∑ F ∈ Fintype.piFinset C, (1 + u) ^ (((step F)^[i] σ).G.card) ≤
        (1 + expm1^[i] u) ^ σ.G.card * ((Fintype.piFinset C).card : ℝ) := by
  induction i with
  | zero =>
    intro σ _ C _
    simp [Finset.sum_const, mul_comm]
  | succ i ih =>
    intro σ hσ C hC
    have hnn := expm1_iterate_nonneg hu i
    set a := 1 + expm1^[i] u with ha
    have ha1 : 1 ≤ a := by rw [ha]; linarith
    obtain ⟨hGQ, hBQ, hBG⟩ := hσ
    have hσ : σ.Valid := ⟨hGQ, hBQ, hBG⟩
    simp_rw [Function.iterate_succ_apply, step_eq]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun F => σ.B.filter (fun y => F y ∈ σ.G))
      (t := σ.B.powerset) (fun F _ => Finset.mem_powerset.mpr (Finset.filter_subset _ _))]
    have hfib : ∀ G' ∈ σ.B.powerset,
        ∑ F ∈ (Fintype.piFinset C).filter (fun F => σ.B.filter (fun y => F y ∈ σ.G) = G'),
          (1 + u) ^ (((step F)^[i] (σ.next (σ.B.filter (fun y => F y ∈ σ.G)))).G.card) ≤
        a ^ G'.card * ((σ.G.card : ℝ) ^ G'.card * ((σ.Q \ σ.G).card : ℝ) ^ (σ.B.card - G'.card) *
          ∏ y ∈ σ.Bᶜ, ((C y).card : ℝ)) := by
      intro G' hG'
      have hG'B := Finset.mem_powerset.mp hG'
      have hrw : ∑ F ∈ (Fintype.piFinset C).filter (fun F => σ.B.filter (fun y => F y ∈ σ.G) = G'),
          (1 + u) ^ (((step F)^[i] (σ.next (σ.B.filter (fun y => F y ∈ σ.G)))).G.card) =
          ∑ F ∈ (Fintype.piFinset C).filter (fun F => σ.B.filter (fun y => F y ∈ σ.G) = G'),
          (1 + u) ^ (((step F)^[i] (σ.next G')).G.card) :=
        Finset.sum_congr rfl fun F hF => by rw [(Finset.mem_filter.mp hF).2]
      rw [hrw, fiber_eq σ hσ C hC hG'B, ← card_fiber σ C hG'B]
      refine ih (σ.next G') (hσ.next hG'B) (fiberSets σ C G') fun y hy => ?_
      have hy' := Finset.mem_sdiff.mp hy
      simp [fiberSets, hy'.2, hy'.1, St.next]
    refine (Finset.sum_le_sum hfib).trans ?_
    set R : ℝ := ∏ y ∈ σ.Bᶜ, ((C y).card : ℝ) with hR
    have hsum : ∑ G' ∈ σ.B.powerset, a ^ G'.card * ((σ.G.card : ℝ) ^ G'.card *
        ((σ.Q \ σ.G).card : ℝ) ^ (σ.B.card - G'.card) * R) =
        (a * σ.G.card + ((σ.Q \ σ.G).card : ℝ)) ^ σ.B.card * R := by
      calc _ = ∑ G' ∈ σ.B.powerset, ((a * σ.G.card) ^ G'.card *
            ((σ.Q \ σ.G).card : ℝ) ^ (σ.B.card - G'.card)) * R :=
            Finset.sum_congr rfl fun G' _ => by rw [mul_pow]; ring
        _ = _ := by rw [← Finset.sum_mul, Finset.sum_pow_mul_eq_add_pow]
    rw [hsum]
    have hQcard : (σ.Q.card : ℝ) = σ.G.card + ((σ.Q \ σ.G).card : ℝ) := by
      have := Finset.card_sdiff_add_card_eq_card hGQ
      rw [← this]; push_cast; ring
    have hBle : (σ.B.card : ℝ) ≤ σ.G.card + ((σ.Q \ σ.G).card : ℝ) := by
      rw [← hQcard]; exact_mod_cast Finset.card_le_card hBQ
    have hb := binom_exp_bound (nB := σ.B.card) ha1 (Nat.cast_nonneg _) (Nat.cast_nonneg _) hBle
    have hcard := card_box σ C hC
    rw [hcard, hQcard]
    have hexp : Real.exp ((a - 1) * σ.G.card) = (1 + expm1^[i + 1] u) ^ σ.G.card := by
      rw [mul_comm, Real.exp_nat_mul, Function.iterate_succ_apply']
      have : a - 1 = expm1^[i] u := by rw [ha]; ring
      rw [this]; unfold expm1; ring_nf
    have hR0 : 0 ≤ R := Finset.prod_nonneg fun y _ => Nat.cast_nonneg _
    calc (a * σ.G.card + ((σ.Q \ σ.G).card : ℝ)) ^ σ.B.card * R
        ≤ ((σ.G.card : ℝ) + ((σ.Q \ σ.G).card : ℝ)) ^ σ.B.card *
            Real.exp ((a - 1) * σ.G.card) * R := mul_le_mul_of_nonneg_right hb hR0
      _ = _ := by rw [hexp, Function.iterate_succ_apply, hR]; ring


/-! ### Layers -/

@[expose]
def root (c : Cap) : St Cap := ⟨Finset.univ.erase c, Finset.univ, {c}⟩

theorem root_valid (c : Cap) : (root c).Valid := by
  refine ⟨Finset.subset_univ _, Finset.subset_univ _, ?_⟩
  simp [root]

/-- The `j`-th layer of the backward exploration from `c`. -/
@[expose]
def layer (F : Cap → Cap) (c : Cap) (j : ℕ) : Finset Cap := ((step F)^[j] (root c)).G

theorem layer_zero (F : Cap → Cap) (c : Cap) : layer F c 0 = {c} := rfl

theorem layer_succ (F : Cap → Cap) (c : Cap) (j : ℕ) :
    layer F c (j + 1) = ((step F)^[j] (root c)).B.filter (fun y => F y ∈ layer F c j) := by
  simp only [layer, Function.iterate_succ_apply']
  rfl

omit [DecidableEq Cap] in
theorem mem_inTreeOf_succ (F : Cap → Cap) (c : Cap) (j : ℕ) (y : Cap) :
    y ∈ inTreeOf F (j + 1) c ↔ y = c ∨ F y ∈ inTreeOf F j c := by
  simp only [mem_inTreeOf_iff]
  constructor
  · rintro ⟨a, ha, h⟩
    cases a with
    | zero => exact Or.inl h
    | succ a => exact Or.inr ⟨a, by omega, by simpa [Function.iterate_succ_apply] using h⟩
  · rintro (h | ⟨a, ha, h⟩)
    · exact ⟨0, by omega, h⟩
    · exact ⟨a + 1, by omega, by simpa [Function.iterate_succ_apply] using h⟩

omit [DecidableEq Cap] in
theorem mem_inTreeOf_self (F : Cap → Cap) (c : Cap) (j : ℕ) : c ∈ inTreeOf F j c :=
  (mem_inTreeOf_iff _ _ _ _).mpr ⟨0, Nat.zero_le _, rfl⟩

omit [DecidableEq Cap] in
theorem inTreeOf_zero (F : Cap → Cap) (c : Cap) : inTreeOf F 0 c = {c} := by
  ext y; simp [mem_inTreeOf_iff]

omit [DecidableEq Cap] in
theorem inTreeOf_mono (F : Cap → Cap) (c : Cap) {j : ℕ} {y : Cap} (h : y ∈ inTreeOf F j c) :
    y ∈ inTreeOf F (j + 1) c := by
  obtain ⟨a, ha, h⟩ := (mem_inTreeOf_iff _ _ _ _).mp h
  exact (mem_inTreeOf_iff _ _ _ _).mpr ⟨a, by omega, h⟩

theorem inTreeOf_succ_eq_of_inv {F : Cap → Cap} {c : Cap} {j : ℕ}
    (hB : ((step F)^[j] (root c)).B = Finset.univ \ inTreeOf F j c)
    (hJ : ∀ y, y ∉ inTreeOf F j c → F y ∈ inTreeOf F j c → F y ∈ layer F c j)
    (hG : layer F c j ⊆ inTreeOf F j c) :
    inTreeOf F (j + 1) c = inTreeOf F j c ∪ layer F c (j + 1) := by
  ext y
  simp only [Finset.mem_union]
  constructor
  · intro hy
    by_cases hyT : y ∈ inTreeOf F j c
    · exact Or.inl hyT
    · right
      rw [layer_succ, Finset.mem_filter, hB]
      rcases (mem_inTreeOf_succ F c j y).mp hy with h | h
      · exact absurd (h ▸ mem_inTreeOf_self F c j) hyT
      · exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hyT⟩, hJ y hyT h⟩
  · rintro (h | h)
    · exact inTreeOf_mono F c h
    · rw [layer_succ, Finset.mem_filter] at h
      exact (mem_inTreeOf_succ F c j y).mpr (Or.inr (hG h.2))

/-- The invariants of the exploration. -/
theorem layer_inv (F : Cap → Cap) (c : Cap) (j : ℕ) :
    ((step F)^[j] (root c)).B = Finset.univ \ inTreeOf F j c ∧
    (∀ y, y ∉ inTreeOf F j c → F y ∈ inTreeOf F j c → F y ∈ layer F c j) ∧
    layer F c j ⊆ inTreeOf F j c := by
  induction j with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · ext y; simp [root, inTreeOf_zero]
    · intro y _ h; simpa [layer_zero, inTreeOf_zero] using h
    · simp [layer_zero, inTreeOf_zero]
  | succ j ih =>
    obtain ⟨hB, hJ, hG⟩ := ih
    have hT := inTreeOf_succ_eq_of_inv hB hJ hG
    refine ⟨?_, ?_, ?_⟩
    · have : ((step F)^[j + 1] (root c)).B =
          ((step F)^[j] (root c)).B \ layer F c (j + 1) := by
        rw [Function.iterate_succ_apply', layer_succ]; rfl
      rw [this, hB, hT]
      ext y
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ, true_and, not_or]
    · intro y hy hFy
      rw [hT, Finset.mem_union] at hFy
      rcases hFy with h | h
      · exact absurd ((mem_inTreeOf_succ F c j y).mpr (Or.inr h)) hy
      · exact h
    · rw [hT]; exact Finset.subset_union_right

theorem inTreeOf_succ_eq (F : Cap → Cap) (c : Cap) (j : ℕ) :
    inTreeOf F (j + 1) c = inTreeOf F j c ∪ layer F c (j + 1) :=
  inTreeOf_succ_eq_of_inv (layer_inv F c j).1 (layer_inv F c j).2.1 (layer_inv F c j).2.2

theorem card_inTreeOf_le (F : Cap → Cap) (c : Cap) (L : ℕ) :
    (inTreeOf F L c).card ≤ ∑ j ∈ Finset.range (L + 1), (layer F c j).card := by
  induction L with
  | zero => simp [inTreeOf_zero, layer_zero]
  | succ L ih =>
    rw [Finset.sum_range_succ, inTreeOf_succ_eq]
    exact (Finset.card_union_le _ _).trans (by omega)

/-! ### The moment bound and the tail -/

theorem moment_layer (c : Cap) (j : ℕ) (u : ℝ) (hu : 0 ≤ u) :
    ∑ F : Cap → Cap, (1 + u) ^ (layer F c j).card ≤
      (1 + expm1^[j] u) * ((Fintype.card Cap : ℝ) ^ Fintype.card Cap) := by
  have h := mgf_bound u hu j (root c) (root_valid c) (fun _ => Finset.univ) (fun _ _ => rfl)
  simp only [Fintype.piFinset_univ, Finset.card_univ, Fintype.card_fun, Nat.cast_pow] at h
  simpa [root, layer] using h


theorem count_layer_gt (c : Cap) {L : ℕ} (hL : 1 ≤ L) {j : ℕ} (hj : j ≤ L) {t : ℝ} (ht : 0 ≤ t) :
    ((Finset.univ.filter fun F : Cap → Cap => t < (layer F c j).card).card : ℝ) ≤
      2 * (Fintype.card Cap : ℝ) ^ Fintype.card Cap * Real.exp (-t / (2 * L + 1)) := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  set u : ℝ := 1 / (2 * (L : ℝ)) with hu
  have hu0 : 0 < u := by positivity
  have hmom := moment_layer c j u hu0.le
  have hB1 : expm1^[j] u ≤ 1 / L := iterate_expm1_le hL hj
  have hL1 : (1 : ℝ) / L ≤ 1 := by
    rw [div_le_one hLpos]; exact_mod_cast hL
  set lam : ℝ := Real.log (1 + u) with hlam
  have hlam0 : 0 ≤ lam := Real.log_nonneg (by linarith)
  have hlam1 : 1 / (2 * (L : ℝ) + 1) ≤ lam := by
    have h := Real.one_sub_inv_le_log_of_pos (x := 1 + u) (by linarith)
    have e : 1 - (1 + u)⁻¹ = 1 / (2 * (L : ℝ) + 1) := by
      rw [hu]; field_simp; ring
    linarith
  have hpow : ∀ n : ℕ, (1 + u) ^ n = Real.exp (n * lam) := by
    intro n
    rw [Real.exp_nat_mul, hlam, Real.exp_log (by linarith)]
  set N : ℝ := (Fintype.card Cap : ℝ) ^ Fintype.card Cap with hN
  have hN0 : 0 ≤ N := by positivity
  have hS : ∑ F : Cap → Cap, (1 + u) ^ (layer F c j).card ≤ 2 * N := by
    refine hmom.trans ?_
    nlinarith
  set A := Finset.univ.filter fun F : Cap → Cap => t < (layer F c j).card with hA
  have h1 : (A.card : ℝ) * Real.exp (t * lam) ≤ 2 * N := by
    calc (A.card : ℝ) * Real.exp (t * lam) = ∑ _F ∈ A, Real.exp (t * lam) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ F ∈ A, (1 + u) ^ (layer F c j).card := by
          refine Finset.sum_le_sum fun F hF => ?_
          rw [hpow]
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
            (le_of_lt (Finset.mem_filter.mp hF).2) hlam0)
      _ ≤ ∑ F : Cap → Cap, (1 + u) ^ (layer F c j).card :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ => by positivity)
      _ ≤ 2 * N := hS
  have h2 : (A.card : ℝ) ≤ 2 * N * Real.exp (-(t * lam)) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    exact h1
  refine h2.trans ?_
  gcongr
  have : t / (2 * (L : ℝ) + 1) ≤ t * lam := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hlam1 ht
  linarith [show -t / (2 * (L : ℝ) + 1) = -(t / (2 * (L : ℝ) + 1)) by ring]

/-- The tail bound of Lemma B, for `Cap` an arbitrary finite type. -/
theorem tail_bound (L M : ℕ) (hL : 1 ≤ L) :
    ((Finset.univ.filter fun F : Cap → Cap ↦ ∃ c, M < (inTreeOf F L c).card).card : ℝ) /
      Fintype.card (Cap → Cap) ≤
      2 * L * Fintype.card Cap * Real.exp (-((M : ℝ) - 1) / (L * (2 * L + 1))) := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  rcases Nat.eq_zero_or_pos (Fintype.card Cap) with hN | hN
  · have hE : IsEmpty Cap := Fintype.card_eq_zero_iff.mp hN
    have : (Finset.univ.filter fun F : Cap → Cap ↦ ∃ c, M < (inTreeOf F L c).card) = ∅ := by
      ext F; simp
    simp
  have hNr : (1 : ℝ) ≤ Fintype.card Cap := by exact_mod_cast hN
  have hcardF : (Fintype.card (Cap → Cap) : ℝ) = (Fintype.card Cap : ℝ) ^ Fintype.card Cap := by
    rw [Fintype.card_fun]; push_cast; rfl
  have hFpos : (0 : ℝ) < (Fintype.card Cap : ℝ) ^ Fintype.card Cap := by positivity
  rw [hcardF]
  rcases Nat.eq_zero_or_pos M with hM | hM
  · subst hM
    rw [div_le_iff₀ hFpos]
    have h1 : ((Finset.univ.filter fun F : Cap → Cap ↦ ∃ c, 0 < (inTreeOf F L c).card).card : ℝ)
        ≤ (Fintype.card Cap : ℝ) ^ Fintype.card Cap := by
      rw [← hcardF]; exact_mod_cast Finset.card_filter_le _ _
    refine h1.trans ?_
    have h2 : (1 : ℝ) ≤ Real.exp (-(((0 : ℕ) : ℝ) - 1) / (L * (2 * L + 1))) := by
      apply Real.one_le_exp
      have : (0 : ℝ) < L * (2 * L + 1) := by positivity
      exact div_nonneg (by simp) this.le
    have hL1r : (1 : ℝ) ≤ L := by exact_mod_cast hL
    have h3 : (1 : ℝ) ≤ 2 * L * Fintype.card Cap := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hL1r) (sub_nonneg.mpr hNr)]
    have h4 : (1 : ℝ) ≤ 2 * L * Fintype.card Cap *
        Real.exp (-(((0 : ℕ) : ℝ) - 1) / (L * (2 * L + 1))) := by nlinarith
    exact le_mul_of_one_le_left hFpos.le h4
  · set t : ℝ := ((M : ℝ) - 1) / L with ht
    have ht0 : 0 ≤ t := by
      rw [ht]; apply div_nonneg _ hLpos.le
      have : (1 : ℝ) ≤ M := by exact_mod_cast hM
      linarith
    set bad := Finset.univ.filter fun F : Cap → Cap ↦ ∃ c, M < (inTreeOf F L c).card with hbad
    have hsub : bad ⊆ Finset.univ.biUnion fun c : Cap => (Finset.range L).biUnion fun j =>
        Finset.univ.filter fun F : Cap → Cap => t < (layer F c (j + 1)).card := by
      intro F hF
      obtain ⟨c, hc⟩ := (Finset.mem_filter.mp hF).2
      have h1 := card_inTreeOf_le F c L
      rw [Finset.sum_range_succ', layer_zero] at h1
      simp only [Finset.card_singleton] at h1
      by_contra hno
      have hall : ∀ j ∈ Finset.range L, ((layer F c (j + 1)).card : ℝ) ≤ t := by
        intro j hj
        by_contra hlt
        rw [not_le] at hlt
        exact hno (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _,
          Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩⟩)
      have h2 : (∑ j ∈ Finset.range L, ((layer F c (j + 1)).card : ℝ)) ≤ L * t := by
        calc _ ≤ ∑ _j ∈ Finset.range L, t := Finset.sum_le_sum hall
          _ = L * t := by simp
      have h3 : (M : ℝ) < (inTreeOf F L c).card := by exact_mod_cast hc
      have h4 : ((inTreeOf F L c).card : ℝ) ≤
          (∑ j ∈ Finset.range L, ((layer F c (j + 1)).card : ℝ)) + 1 := by
        exact_mod_cast h1
      have h5 : (L : ℝ) * t = (M : ℝ) - 1 := by rw [ht]; field_simp
      linarith
    have hcount : ∀ c : Cap, ∀ j ∈ Finset.range L,
        ((Finset.univ.filter fun F : Cap → Cap => t < (layer F c (j + 1)).card).card : ℝ) ≤
          2 * (Fintype.card Cap : ℝ) ^ Fintype.card Cap * Real.exp (-t / (2 * L + 1)) :=
      fun c j hj => count_layer_gt c hL (by have := Finset.mem_range.mp hj; omega) ht0
    have hcard : (bad.card : ℝ) ≤ (Fintype.card Cap : ℝ) * (L * (2 * (Fintype.card Cap : ℝ) ^
        Fintype.card Cap * Real.exp (-t / (2 * L + 1)))) := by
      have h1 : bad.card ≤ ∑ c : Cap, ∑ j ∈ Finset.range L,
          (Finset.univ.filter fun F : Cap → Cap => t < (layer F c (j + 1)).card).card :=
        (Finset.card_le_card hsub).trans <| (Finset.card_biUnion_le).trans <|
          Finset.sum_le_sum fun c _ => Finset.card_biUnion_le
      have h2 : (bad.card : ℝ) ≤ ∑ c : Cap, ∑ j ∈ Finset.range L,
          ((Finset.univ.filter fun F : Cap → Cap => t < (layer F c (j + 1)).card).card : ℝ) := by
        exact_mod_cast h1
      refine h2.trans ?_
      calc _ ≤ ∑ _c : Cap, ∑ _j ∈ Finset.range L, 2 * (Fintype.card Cap : ℝ) ^ Fintype.card Cap *
            Real.exp (-t / (2 * L + 1)) :=
            Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun j hj => hcount c j hj
        _ = _ := by simp
    rw [div_le_iff₀ hFpos]
    have he : -t / (2 * (L : ℝ) + 1) = -((M : ℝ) - 1) / (L * (2 * L + 1)) := by
      rw [ht]; field_simp
    rw [he] at hcard
    linarith [hcard]

end InTree

/-- **Lemma B (in-trees)** (draft §7.8, Lemma B), as a counting statement over the uniform
`F : Cap → Cap`: for `L ≥ 1`, the fraction of `F` with some depth-`L` in-tree of more than `M`
elements is at most `2 L |Cap| exp (-(M-1) / (L (2L+1)))`. With `F = capMap split f` for `f`
uniform on `S → S`, `F` is uniform on `Cap → Cap`. -/
theorem inTree_tail_target {Cap : Type} [Fintype Cap] [DecidableEq Cap] (L M : ℕ) (hL : 1 ≤ L) :
    ((Finset.univ.filter fun F : Cap → Cap ↦ ∃ c, M < (inTreeOf F L c).card).card : ℝ) /
      Fintype.card (Cap → Cap) ≤
      2 * L * Fintype.card Cap * Real.exp (-((M : ℝ) - 1) / (L * (2 * L + 1))) :=
  InTree.tail_bound L M hL

end Quantum
