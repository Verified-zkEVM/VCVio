/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: VCVio Contributors
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-!
# The orbit vector of a uniformly random function (the mean half of Lemma C of §7.8)

Let `H : α → β` be a function and `cap : β → α`. The orbit vector of `H` from `c : α` is
`(H c, H (F c), …, H (F^{n-1} c))` with `F = cap ∘ H`. In the duplex over one random function
(`DuplexSplit.lean`), `α = Cap`, `β = Rate × Cap`, `cap = Prod.snd`, and `H c` is the output of
the zero-rate input `(0, c)`: the orbit vector is the squeeze vector `squeezeVec`. The vector of
a group is `Φ_H(y) = (y, orbit vector from cap y)`.

* `Quantum.OrbitMean.mean_orbit_le` (**Lemma C, mean**): for `B ⊆ β^{n+1}`, the average over all
  `H : α → β` of `Pr_y[Φ_H(y) ∈ B]` is at most `|B| / |β|^{n+1} + n (n - 1) / (2 |α|)`, when each
  fibre of `cap` has `|β| / |α|` elements. This is the bound `β_B + (m-1)(m-2)/(2ρ)` of
  §7.8 with `m = n + 1` and `ρ = |α|`.

The proof (Aria Naraghi, *Post-quantum soundness of leanVM*, draft v0.10, §7.8, Lemma C, mean)
is a count over boxes of functions, as in Lemma B (`RandomFunctionInTree.lean`). It follows the
orbit one point at a time, splitting the box `∏ C a` by the value `v` at the current point `c`;
each part is again a box.

* `Ev`: the orbit visits `n` new points and its vector lies in `A`. `count_ev_le`: it holds for at
  most `|A| / |β|^n` of the functions of a box. Each new point fixes one value, which `A` can
  match for `1 / |β|` of the cases.
* `Coll`: the orbit returns, within `n` points, to a point already visited (or to one of a set `T`
  of fixed points). `count_coll_le`: the `j`-th new point lands in the `j` earlier ones with
  probability `j / |α|`, which gives the birthday bound `n (n - 1) / (2 |α|)`.
* `orbVec_mem_imp`: an orbit vector in `A` is an `Ev` or a `Coll` event.

## References

* Aria Naraghi, *Post-quantum soundness of leanVM*, draft v0.10, §7.8
  (`https://github.com/aryaethn/leanvm-pq-soundness`).
-/

public section

open Finset

namespace Quantum

namespace OrbitMean

variable {α β : Type}

/-- The orbit vector of `H` from `c`: the values of `H` at `c, F c, …, F^{n-1} c`, `F = cap ∘ H`. -/
@[expose]
def orbVec (cap : β → α) (H : α → β) (c : α) (n : ℕ) : Fin n → β :=
  fun j ↦ H ((cap ∘ H)^[j] c)

theorem orbVec_succ (cap : β → α) (H : α → β) (c : α) (n : ℕ) :
    orbVec cap H c (n + 1) = Fin.cons (H c) (orbVec cap H (cap (H c)) n) := by
  funext j
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · simp [orbVec]
  · simp [orbVec, Function.iterate_succ_apply]

/-! ## The two events -/

variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- The orbit from `c` returns, within `n` points, to a point of `T` or to an earlier point of its
own orbit. -/
@[expose]
def Coll (cap : β → α) (H : α → β) : ℕ → Finset α → α → Prop
  | 0, _, _ => False
  | n + 1, T, c => c ∈ T ∨ Coll cap H n (insert c T) (cap (H c))

/-- The orbit from `c` has `n` points that are new (not in `T`, pairwise distinct), and its vector
lies in `A`. -/
@[expose]
def Ev (cap : β → α) (H : α → β) : (n : ℕ) → Finset (Fin n → β) → Finset α → α → Prop
  | 0, A, _, _ => A.Nonempty
  | n + 1, A, T, c =>
    c ∉ T ∧ Ev cap H n (Finset.univ.filter fun ψ ↦ (Fin.cons (H c) ψ : Fin (n + 1) → β) ∈ A)
      (insert c T) (cap (H c))

omit [Fintype α] in
/-- An orbit vector in `A` either has all its points new, or it has a collision. -/
theorem orbVec_mem_imp (cap : β → α) (H : α → β) :
    ∀ (n : ℕ) (A : Finset (Fin n → β)) (T : Finset α) (c : α),
      orbVec cap H c n ∈ A → Ev cap H n A T c ∨ Coll cap H n T c := by
  intro n
  induction n with
  | zero => exact fun A T c h ↦ Or.inl ⟨_, h⟩
  | succ n ih =>
    intro A T c h
    by_cases hc : c ∈ T
    · exact Or.inr (Or.inl hc)
    · rw [orbVec_succ] at h
      rcases ih (Finset.univ.filter fun ψ ↦ (Fin.cons (H c) ψ : Fin (n + 1) → β) ∈ A)
        (insert c T) (cap (H c)) (by simpa using h) with h1 | h1
      · exact Or.inl ⟨hc, h1⟩
      · exact Or.inr (Or.inr h1)

/-! ## Boxes of functions -/


/-- The functions whose value at `a` lies in `C a`. -/
abbrev box (C : α → Finset β) : Finset (α → β) := Fintype.piFinset C

omit [Fintype β] [DecidableEq β] in
/-- Fixing the value at `c` to `v` is a box with the factor at `c` replaced by `{v}`. -/
theorem card_box_update (C : α → Finset β) (c : α) (v : β) :
    (box (Function.update C c {v})).card * (C c).card = (box C).card := by
  classical
  rw [Fintype.card_piFinset, Fintype.card_piFinset,
    ← Finset.mul_prod_erase Finset.univ (fun a ↦ (C a).card) (Finset.mem_univ c),
    ← Finset.mul_prod_erase Finset.univ
      (fun a ↦ (Function.update C c {v} a).card) (Finset.mem_univ c)]
  have : ∏ a ∈ Finset.univ.erase c, (Function.update C c {v} a).card =
      ∏ a ∈ Finset.univ.erase c, (C a).card :=
    Finset.prod_congr rfl fun a ha ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase ha)]
  rw [this]
  simp [Function.update_self]
  ring

omit [Fintype β] [DecidableEq β] in
/-- The functions of a box split by their value `v` at `c`. -/
theorem card_filter_box_eq_sum (C : α → Finset β) (c : α) (E : (α → β) → Prop)
    [DecidablePred E] :
    ((box C).filter E).card =
      ∑ v ∈ C c, ((box (Function.update C c {v})).filter E).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := fun H : α → β ↦ H c) (t := C c)]
  · refine Finset.sum_congr rfl fun v hv ↦ ?_
    congr 1
    simp only [box]
    rw [Fintype.piFinset_update_singleton_eq_filter_piFinset_eq C c hv]
    ext H
    simp only [Finset.mem_filter]
    tauto
  · intro H hH
    exact (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hH).1) c

omit [Fintype β] [DecidableEq β] in
theorem mem_box_update_apply {C : α → Finset β} {c : α} {v : β} {H : α → β}
    (h : H ∈ box (Function.update C c {v})) : H c = v := by
  have := Fintype.mem_piFinset.mp h c
  simpa using this

theorem sum_card_cons {n : ℕ} (A : Finset (Fin (n + 1) → β)) :
    ∑ v : β, (Finset.univ.filter fun ψ : Fin n → β ↦
      (Fin.cons v ψ : Fin (n + 1) → β) ∈ A).card = A.card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun φ : Fin (n + 1) → β ↦ φ 0)
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  refine Finset.card_nbij' (fun ψ ↦ (Fin.cons v ψ : Fin (n + 1) → β)) (fun φ ↦ Fin.tail φ)
    ?_ ?_ ?_ ?_
  · intro ψ hψ
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hψ
    simp [hψ]
  · intro φ hφ
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hφ
    obtain ⟨hA, h0⟩ := hφ
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    rw [← h0, Fin.cons_self_tail]
    exact hA
  · intro ψ _
    simp
  · intro φ hφ
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hφ
    obtain ⟨-, h0⟩ := hφ
    subst h0
    exact Fin.cons_self_tail φ

/-! ## Counting the new-points event -/

open Classical in
/-- **The new-points event.** In a box `∏ C a` with `C = univ` outside `T`, the functions whose
orbit from `c` has `n` new points and a vector in `A` are at most `|A| / |β|^n` of the box. -/
theorem count_ev_le (cap : β → α) [Nonempty β] :
    ∀ (n : ℕ) (A : Finset (Fin n → β)) (T : Finset α) (c : α) (C : α → Finset β),
      (∀ q, q ∉ T → C q = Finset.univ) →
      ((box C).filter fun H ↦ Ev cap H n A T c).card * (Fintype.card β) ^ n ≤
        A.card * (box C).card := by
  intro n
  induction n with
  | zero =>
    intro A T c C _
    by_cases hA : A.Nonempty
    · have : 1 ≤ A.card := Finset.card_pos.mpr hA
      calc ((box C).filter fun H ↦ Ev cap H 0 A T c).card * (Fintype.card β) ^ 0
          ≤ (box C).card := by
            rw [pow_zero, mul_one]
            exact Finset.card_filter_le _ _
        _ ≤ A.card * (box C).card := Nat.le_mul_of_pos_left _ this
    · have : ((box C).filter fun H ↦ Ev cap H 0 A T c) = ∅ := by
        refine Finset.filter_false_of_mem fun H _ ↦ ?_
        simpa [Ev] using hA
      simp [this]
  | succ n ih =>
    intro A T c C hC
    by_cases hc : c ∈ T
    · have : ((box C).filter fun H ↦ Ev cap H (n + 1) A T c) = ∅ :=
        Finset.filter_false_of_mem fun H _ ↦ by simp [Ev, hc]
      simp [this]
    · have hCc : C c = Finset.univ := hC c hc
      set Av : β → Finset (Fin n → β) := fun v ↦
        Finset.univ.filter fun ψ ↦ (Fin.cons v ψ : Fin (n + 1) → β) ∈ A with hAv
      have hpart : ((box C).filter fun H ↦ Ev cap H (n + 1) A T c).card =
          ∑ v : β, ((box (Function.update C c {v})).filter
            fun H ↦ Ev cap H n (Av v) (insert c T) (cap v)).card := by
        rw [card_filter_box_eq_sum C c, hCc]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        congr 1
        refine Finset.filter_congr fun H hH ↦ ?_
        have hHc := mem_box_update_apply hH
        simp only [Ev, hc, not_false_eq_true, true_and, hHc, hAv]
      have hbox : ∀ v : β, (box (Function.update C c {v})).card * Fintype.card β =
          (box C).card := by
        intro v
        rw [← card_box_update C c v, hCc]
        simp
      have hv : ∀ v : β, ((box (Function.update C c {v})).filter
            fun H ↦ Ev cap H n (Av v) (insert c T) (cap v)).card * (Fintype.card β) ^ n ≤
          (Av v).card * (box (Function.update C c {v})).card := by
        intro v
        refine ih (Av v) (insert c T) (cap v) (Function.update C c {v}) fun q hq ↦ ?_
        rw [Function.update_of_ne (fun h ↦ hq (by simp [h]))]
        exact hC q (fun h ↦ hq (Finset.mem_insert_of_mem h))
      calc ((box C).filter fun H ↦ Ev cap H (n + 1) A T c).card * (Fintype.card β) ^ (n + 1)
          = ∑ v : β, (((box (Function.update C c {v})).filter
              fun H ↦ Ev cap H n (Av v) (insert c T) (cap v)).card *
                (Fintype.card β) ^ n) * Fintype.card β := by
            rw [hpart, Finset.sum_mul, pow_succ]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            ring
        _ ≤ ∑ v : β, ((Av v).card * (box (Function.update C c {v})).card) * Fintype.card β :=
            Finset.sum_le_sum fun v _ ↦ Nat.mul_le_mul_right _ (hv v)
        _ = ∑ v : β, (Av v).card * (box C).card := by
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [mul_assoc, hbox v]
        _ = A.card * (box C).card := by
            rw [← Finset.sum_mul]
            congr 1
            exact sum_card_cons A

/-! ## Counting the collision event -/

omit [DecidableEq β] in
open Classical in
/-- **The collision event** (birthday bound). Each fibre of `cap` has `|β| / |α|` elements. In a
box `∏ C a` with `C = univ` outside `T`, and `c ∉ T`, the functions whose orbit from `c` meets `T`
or itself within `n + 1` points are at most `(n (n + 1) / 2 + n |T|) / |α|` of the box. -/
theorem count_coll_le (cap : β → α) [Nonempty β]
    (hcap : ∀ a : α, (Finset.univ.filter fun v : β ↦ cap v = a).card * Fintype.card α =
      Fintype.card β) :
    ∀ (n : ℕ) (T : Finset α) (c : α) (C : α → Finset β),
      (∀ q, q ∉ T → C q = Finset.univ) → c ∉ T →
      2 * ((box C).filter fun H ↦ Coll cap H (n + 1) T c).card * Fintype.card α ≤
        (n * (n + 1) + 2 * n * T.card) * (box C).card := by
  intro n
  induction n with
  | zero =>
    intro T c C _ hc
    have : ((box C).filter fun H ↦ Coll cap H 1 T c) = ∅ :=
      Finset.filter_false_of_mem fun H _ ↦ by simp [Coll, hc]
    simp [this]
  | succ n ih =>
    intro T c C hC hc
    have hCc : C c = Finset.univ := hC c hc
    set T' := insert c T with hT'
    have hT'card : T'.card = T.card + 1 := Finset.card_insert_of_notMem hc
    have hbox : ∀ v : β, (box (Function.update C c {v})).card * Fintype.card β =
        (box C).card := by
      intro v
      rw [← card_box_update C c v, hCc]
      simp
    -- the common size `b` of the parts
    obtain ⟨v₀⟩ := ‹Nonempty β›
    set b := (box (Function.update C c {v₀})).card with hb
    have hbv : ∀ v, (box (Function.update C c {v})).card = b := by
      intro v
      have hβ : 0 < Fintype.card β := Fintype.card_pos
      exact Nat.eq_of_mul_eq_mul_right hβ ((hbox v).trans (hbox v₀).symm)
    have hpart : ((box C).filter fun H ↦ Coll cap H (n + 2) T c).card =
        ∑ v : β, ((box (Function.update C c {v})).filter
          fun H ↦ Coll cap H (n + 1) T' (cap v)).card := by
      rw [card_filter_box_eq_sum C c, hCc]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      congr 1
      refine Finset.filter_congr fun H hH ↦ ?_
      have hHc := mem_box_update_apply hH
      simp only [Coll, hc, false_or, hHc, hT']
    have hv : ∀ v : β, 2 * ((box (Function.update C c {v})).filter
          fun H ↦ Coll cap H (n + 1) T' (cap v)).card * Fintype.card α ≤
        (if cap v ∈ T' then 2 * Fintype.card α * b else 0) +
          (n * (n + 1) + 2 * n * T'.card) * b := by
      intro v
      by_cases hcv : cap v ∈ T'
      · have h1 : ((box (Function.update C c {v})).filter
            fun H ↦ Coll cap H (n + 1) T' (cap v)).card ≤ b := by
          rw [← hbv v]; exact Finset.card_filter_le _ _
        simp only [hcv, ↓reduceIte]
        calc _ ≤ 2 * b * Fintype.card α := by
              rw [mul_assoc, mul_assoc]
              exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h1)
          _ ≤ _ := by nlinarith [Nat.zero_le ((n * (n + 1) + 2 * n * T'.card) * b)]
      · have := ih T' (cap v) (Function.update C c {v}) (fun q hq ↦ by
          rw [Function.update_of_ne (fun h ↦ hq (by simp [hT', h]))]
          exact hC q (fun h ↦ hq (Finset.mem_insert_of_mem h))) hcv
        simp only [hcv, ↓reduceIte, zero_add]
        rw [hbv v] at this
        exact this
    have hV1 : (Finset.univ.filter fun v : β ↦ cap v ∈ T').card * Fintype.card α =
        T'.card * Fintype.card β := by
      rw [Finset.card_eq_sum_card_fiberwise (s := Finset.univ.filter fun v : β ↦ cap v ∈ T')
        (f := cap) (t := T') (fun v hv ↦ by simpa using hv), Finset.sum_mul]
      calc ∑ a ∈ T', ((Finset.univ.filter fun v : β ↦ cap v ∈ T').filter
            fun v ↦ cap v = a).card * Fintype.card α
          = ∑ a ∈ T', Fintype.card β := by
            refine Finset.sum_congr rfl fun a ha ↦ ?_
            rw [← hcap a]
            congr 2
            ext v
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · exact fun h ↦ h.2
            · exact fun h ↦ ⟨h ▸ ha, h⟩
        _ = T'.card * Fintype.card β := by simp
    calc 2 * ((box C).filter fun H ↦ Coll cap H (n + 1 + 1) T c).card * Fintype.card α
        = ∑ v : β, 2 * ((box (Function.update C c {v})).filter
            fun H ↦ Coll cap H (n + 1) T' (cap v)).card * Fintype.card α := by
          rw [hpart, Finset.mul_sum, Finset.sum_mul]
      _ ≤ ∑ v : β, ((if cap v ∈ T' then 2 * Fintype.card α * b else 0) +
            (n * (n + 1) + 2 * n * T'.card) * b) := Finset.sum_le_sum fun v _ ↦ hv v
      _ = (Finset.univ.filter fun v : β ↦ cap v ∈ T').card * (2 * Fintype.card α * b) +
            Fintype.card β * ((n * (n + 1) + 2 * n * T'.card) * b) := by
          rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
            Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, Finset.card_univ]
      _ = ((n + 1) * (n + 1 + 1) + 2 * (n + 1) * T.card) * (box C).card := by
          rw [← hbox v₀, ← hb]
          have : (Finset.univ.filter fun v : β ↦ cap v ∈ T').card * (2 * Fintype.card α * b) =
              2 * (T'.card * Fintype.card β) * b := by
            rw [← hV1]; ring
          rw [this, hT'card]
          ring

/-! ## The mean -/

omit [DecidableEq β] in
theorem box_univ : box (fun _ : α ↦ (Finset.univ : Finset β)) = Finset.univ :=
  Fintype.piFinset_univ

omit [DecidableEq β] in
theorem card_univ_fun : (Finset.univ : Finset (α → β)).card =
    Fintype.card β ^ Fintype.card α := by
  simp [Finset.card_univ]

/-- **Lemma C, mean (counting form).** Let each fibre of `cap` have `|β| / |α|` elements. For
`B ⊆ β^{n+1}`, the number of pairs `(H, y)` with `(y, orbit vector of H from cap y) ∈ B`, over all
`|β|^|α|` functions `H : α → β` and all `|β|` points `y`, is at most
`|B| |β|^{|α|} / |β|^n + |β|^{|α|+1} n (n - 1) / (2 |α|)`. -/
theorem sum_card_le (cap : β → α) [Nonempty β]
    (hcap : ∀ a : α, (Finset.univ.filter fun v : β ↦ cap v = a).card * Fintype.card α =
      Fintype.card β) (n : ℕ) (B : Finset (Fin (n + 1) → β)) :
    ((∑ H : α → β, (Finset.univ.filter fun y : β ↦
        (Fin.cons y (orbVec cap H (cap y) n) : Fin (n + 1) → β) ∈ B).card : ℕ) : ℝ) ≤
      (B.card : ℝ) * (Fintype.card β : ℝ) ^ Fintype.card α / (Fintype.card β : ℝ) ^ n +
        (Fintype.card β : ℝ) ^ (Fintype.card α + 1) * ((n : ℝ) * (n - 1) / 2) /
          (Fintype.card α : ℝ) := by
  classical
  set R : ℕ := Fintype.card β ^ Fintype.card α with hR
  have hNpos : (0 : ℝ) < Fintype.card β := by exact_mod_cast Fintype.card_pos
  have hapos : (0 : ℝ) < Fintype.card α := by
    have : 0 < Fintype.card α := by
      refine Fintype.card_pos_iff.mpr ?_
      by_contra hne
      rw [not_nonempty_iff] at hne
      obtain ⟨v₀⟩ := ‹Nonempty β›
      exact (hne.false (cap v₀)).elim
    exact_mod_cast this
  have hswap : (∑ H : α → β, (Finset.univ.filter fun y : β ↦
        (Fin.cons y (orbVec cap H (cap y) n) : Fin (n + 1) → β) ∈ B).card) =
      ∑ y : β, (Finset.univ.filter fun H : α → β ↦
        (Fin.cons y (orbVec cap H (cap y) n) : Fin (n + 1) → β) ∈ B).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  set By : β → Finset (Fin n → β) := fun y ↦
    Finset.univ.filter fun ψ ↦ (Fin.cons y ψ : Fin (n + 1) → β) ∈ B with hBy
  have hEv : ∀ y : β, ((Finset.univ.filter fun H : α → β ↦
      Ev cap H n (By y) ∅ (cap y)).card : ℝ) * (Fintype.card β : ℝ) ^ n ≤ (By y).card * R := by
    intro y
    have h := count_ev_le cap n (By y) ∅ (cap y) (fun _ ↦ Finset.univ) (fun q _ ↦ rfl)
    rw [box_univ, card_univ_fun] at h
    exact_mod_cast h
  have hK : ∀ y : β, ((Finset.univ.filter fun H : α → β ↦ Coll cap H n ∅ (cap y)).card : ℝ) ≤
      (R : ℝ) * ((n : ℝ) * (n - 1) / 2 / Fintype.card α) := by
    intro y
    cases n with
    | zero =>
      have : (Finset.univ.filter fun H : α → β ↦ Coll cap H 0 ∅ (cap y)) = ∅ :=
        Finset.filter_false_of_mem fun H _ ↦ by simp [Coll]
      simp [this]
    | succ m =>
      have h := count_coll_le cap hcap m ∅ (cap y) (fun _ ↦ Finset.univ) (fun q _ ↦ rfl)
        (by simp)
      rw [box_univ, card_univ_fun, Finset.card_empty] at h
      have h' : (2 * ((Finset.univ.filter fun H : α → β ↦ Coll cap H (m + 1) ∅ (cap y)).card : ℝ)
          * Fintype.card α) ≤ (m * (m + 1) : ℝ) * R := by
        have := (Nat.cast_le (α := ℝ)).mpr h
        push_cast at this ⊢
        rw [hR]
        push_cast
        linarith
      push_cast
      rw [div_div, mul_div_assoc', le_div_iff₀ (by positivity)]
      nlinarith [h']
  have hsum : ((∑ H : α → β, (Finset.univ.filter fun y : β ↦
        (Fin.cons y (orbVec cap H (cap y) n) : Fin (n + 1) → β) ∈ B).card : ℕ) : ℝ) ≤
      ∑ y : β, ((By y).card * R / (Fintype.card β : ℝ) ^ n +
        R * ((n : ℝ) * (n - 1) / 2 / Fintype.card α)) := by
    rw [hswap, Nat.cast_sum]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    have hsub : (Finset.univ.filter fun H : α → β ↦
          (Fin.cons y (orbVec cap H (cap y) n) : Fin (n + 1) → β) ∈ B) ⊆
        (Finset.univ.filter fun H : α → β ↦ Ev cap H n (By y) ∅ (cap y)) ∪
          (Finset.univ.filter fun H : α → β ↦ Coll cap H n ∅ (cap y)) := by
      intro H hH
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hH
      have := orbVec_mem_imp cap H n (By y) ∅ (cap y) (by simpa [hBy] using hH)
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact this
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hcard' : ((Finset.univ.filter fun H : α → β ↦
          (Fin.cons y (orbVec cap H (cap y) n) : Fin (n + 1) → β) ∈ B).card : ℝ) ≤
        ((Finset.univ.filter fun H : α → β ↦ Ev cap H n (By y) ∅ (cap y)).card : ℝ) +
          ((Finset.univ.filter fun H : α → β ↦ Coll cap H n ∅ (cap y)).card : ℝ) := by
      exact_mod_cast hcard
    have hE : ((Finset.univ.filter fun H : α → β ↦ Ev cap H n (By y) ∅ (cap y)).card : ℝ) ≤
        (By y).card * R / (Fintype.card β : ℝ) ^ n := by
      rw [le_div_iff₀ (pow_pos hNpos n)]
      exact hEv y
    linarith [hK y]
  refine hsum.trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp_rw [mul_div_assoc]
  rw [← Finset.sum_mul]
  have hB : (∑ y : β, ((By y).card : ℝ)) = B.card := by
    exact_mod_cast sum_card_cons B
  rw [hB, hR]
  push_cast
  rw [pow_succ]
  field_simp

end OrbitMean

end Quantum
