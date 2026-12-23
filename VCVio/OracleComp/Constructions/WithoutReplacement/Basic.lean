/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
public import ToMathlib.Data.List.Count
public import ToMathlib.Probability.NegativeHypergeometric
public import VCVio.OracleComp.ProbComp.Basic
public import VCVio.OracleComp.Constructions.UniformFinMeasure

/-!
# Drawing without replacement until enough successes

`drawUntil accept r pool` draws uniformly from `pool` without replacement and stops as soon as `r`
accepting values have been collected, or when the pool runs out. It returns the values drawn, in
order, so a caller can read off both how many draws it made and which of them accepted.

`lintegral_evalDist_length_drawUntil` identifies its expected number of draws with the negative
hypergeometric recursion `NegHypergeom.expectedDraws`, and `lintegral_evalDist_length_drawUntil_le`
gives the resulting closed-form bound. Exhaustion needs no separate treatment: the loop simply
returns the whole pool, and `NegHypergeom.expectedDraws_le` already covers that case.

## Main definitions

* `ProbComp.drawUntil accept r pool`: draw uniformly without replacement from `pool` until `r`
  drawn values are accepted or the pool is empty, and return the values drawn, in order.

## Main statements

* `ProbComp.drawUntil_map`: relabelling the pool by any map relabels the values drawn.
* `ProbComp.subperm_of_mem_support_drawUntil`: what a run draws is, up to order, a sublist of the
  pool.
* `ProbComp.countP_of_mem_support_drawUntil`: every run collects `min r (pool.countP accept)`
  accepting values.
* `ProbComp.lintegral_evalDist_length_drawUntil`: the expected number of draws is
  `NegHypergeom.expectedDraws` at the pool's length, its number of accepting values and `r`.
* `ProbComp.lintegral_evalDist_length_drawUntil_le`: the expected number of draws is at most
  `r * (pool.length + 1) / (pool.countP accept + 1)`.

## Implementation notes

The pool is a `List`, not a `Finset`, because a draw is an index rather than a value: that keeps
the loop in `ProbComp` with no failure branch, makes the recursion terminate on the pool's length,
and costs nothing, since positions are what the counting argument uses anyway. Duplicates in the
pool are allowed and are counted as distinct.

The draw count is observed by mapping `List.length` over the loop, then integrating against its
output measure. The pool's value type needs no measurable-space instance.
-/

public section

open scoped ENNReal
open MeasureTheory

universe u

namespace List

variable {α : Type u} {p : α → Bool}

/-- Deleting an accepting position lowers the accepting count by one. -/
theorem countP_eraseIdx_of_pos {l : List α} {i : ℕ} (hi : i < l.length) (hp : p l[i] = true) :
    (l.eraseIdx i).countP p + 1 = l.countP p := by
  simpa [hp] using (getElem_cons_eraseIdx_perm hi).countP_eq p

/-- In a duplicate-free list, deleting a position removes that value entirely. -/
theorem getElem_notMem_eraseIdx {l : List α} (hl : l.Nodup) {i : ℕ} (hi : i < l.length) :
    l[i] ∉ l.eraseIdx i :=
  (nodup_cons.mp ((getElem_cons_eraseIdx_perm hi).nodup_iff.mpr hl)).1

/-- Deleting a rejecting position leaves the accepting count alone. -/
theorem countP_eraseIdx_of_neg {l : List α} {i : ℕ} (hi : i < l.length) (hp : p l[i] = false) :
    (l.eraseIdx i).countP p = l.countP p := by
  simpa [hp] using (getElem_cons_eraseIdx_perm hi).countP_eq p

end List

namespace ProbComp

variable {S : Type}

/-! ## Expected length of a list-valued computation -/

/-- Prefixing a fixed value adds exactly one to the expected length. -/
theorem lintegral_evalDist_length_cons_map (y : S) (mc : ProbComp (List S)) :
    (∫⁻ n, (n : ENNReal) ∂𝒟[List.length <$> ((y :: ·) <$> mc)]) =
      (∫⁻ n, (n : ENNReal) ∂𝒟[List.length <$> mc]) + 1 := by
  simp [Functor.map_map]

/-! ## The loop -/

/-- Draw uniformly at random from `pool` without replacement, keeping every value drawn, until `r`
of them have been accepted or the pool is exhausted. -/
@[expose]
def drawUntil (accept : S → Bool) : ℕ → List S → ProbComp (List S)
  | 0, _ => pure []
  | _ + 1, [] => pure []
  | r + 1, x :: xs => do
      let i ← $[0..xs.length]
      let y := (x :: xs)[(i : ℕ)]'(by simpa using i.isLt)
      (y :: ·) <$> drawUntil accept (if accept y then r else r + 1) ((x :: xs).eraseIdx i)
  termination_by _ l => l.length
  decreasing_by grind

@[simp] theorem drawUntil_zero (accept : S → Bool) (l : List S) :
    drawUntil accept 0 l = pure [] := by rw [drawUntil]

@[simp] theorem drawUntil_nil (accept : S → Bool) (r : ℕ) :
    drawUntil accept r [] = pure [] := by cases r <;> rw [drawUntil]

theorem drawUntil_cons (accept : S → Bool) (r : ℕ) (x : S) (xs : List S) :
    drawUntil accept (r + 1) (x :: xs) =
      (do
        let i ← $[0..xs.length]
        let y := (x :: xs)[(i : ℕ)]'(by simpa using i.isLt)
        (y :: ·) <$>
          drawUntil accept (if accept y then r else r + 1) ((x :: xs).eraseIdx i)) := by
  rw [drawUntil]

/-- A uniform draw from `Fin (a + 1)` can be read as one from `Fin (b + 1)` when `a = b`. Stated
with free bounds so that the cast can be moved past a dependent continuation. -/
theorem uniformFin_bind_congr {α : Type} {a b : ℕ} (h : a = b) (f : Fin (a + 1) → ProbComp α) :
    ($[0..a] >>= f) = $[0..b] >>= fun i => f (Fin.cast (by omega) i) := by
  subst h
  rfl

/-- Relabelling the pool relabels the run. The loop samples positions, never values, so any map of
the pool commutes with it, injective or not. -/
theorem drawUntil_map {T : Type} (g : S → T) (accept : T → Bool) (n : ℕ) :
    ∀ (r : ℕ) (l : List S), l.length = n →
      drawUntil accept r (l.map g) = List.map g <$> drawUntil (accept ∘ g) r l := by
  rintro r l -
  induction r, l using drawUntil.induct (accept ∘ g) with
  | case1 | case2 => simp
  | case3 r x xs ih =>
      rw [List.map_cons, drawUntil_cons, drawUntil_cons, map_bind,
        uniformFin_bind_congr (List.length_map g)]
      refine bind_congr fun i => ?_
      simp only [← List.map_cons, List.getElem_map, List.eraseIdx_map, Fin.val_cast]
      exact (congrArg _ (ih i)).trans (by simp)

/-! ## What the loop returns

Success is a property of the pool alone: the loop collects `r` accepting values exactly when the
pool holds that many, and otherwise stops having drained it. A caller can therefore read off from
the pool, before running the loop, whether it will collect `r` accepting values. -/

/-- A run against a nonempty pool draws at some index, and what follows is a run against the pool
with that index removed. -/
theorem mem_support_drawUntil_cons_iff (accept : S → Bool) (r : ℕ) (x : S) (xs : List S)
    {d : List S} :
    d ∈ support (drawUntil accept (r + 1) (x :: xs)) ↔
      ∃ i : Fin (xs.length + 1),
        d = ((x :: xs)[(i : ℕ)]'(by simpa using i.isLt)) :: d.tail ∧
          d.tail ∈ support (drawUntil accept
            (if accept ((x :: xs)[(i : ℕ)]'(by simpa using i.isLt)) then r else r + 1)
            ((x :: xs).eraseIdx i)) := by
  simp only [drawUntil_cons, mem_support_bind_iff, support_map, Set.mem_image]
  exact ⟨fun ⟨i, _, _, h, hd⟩ => ⟨i, by subst hd; exact ⟨rfl, h⟩⟩,
    fun ⟨i, hd, h⟩ => ⟨i, by simp, _, h, hd.symm⟩⟩

/-- A run draws each pool entry at most once, in some order. -/
theorem subperm_of_mem_support_drawUntil (accept : S → Bool) (r : ℕ) (l : List S) :
    ∀ d ∈ support (drawUntil accept r l), d.Subperm l := by
  induction r, l using drawUntil.induct accept with
  | case1 | case2 => simp
  | case3 r x xs ih =>
      intro d hd
      obtain ⟨i, hd, hrest⟩ := (mem_support_drawUntil_cons_iff accept r x xs).mp hd
      rw [hd]
      exact ((List.subperm_cons _).2 (ih i _ hrest)).trans
        (List.getElem_cons_eraseIdx_perm i.isLt).subperm

/-- Every value that a run draws comes from the pool. -/
theorem mem_of_mem_support_drawUntil (accept : S → Bool) (n : ℕ) :
    ∀ (r : ℕ) (l : List S), l.length = n → ∀ d ∈ support (drawUntil accept r l),
      ∀ y ∈ d, y ∈ l :=
  fun r l _ d hd _ hy => (subperm_of_mem_support_drawUntil accept r l d hd).subset hy

/-- A run on a pool without duplicates draws no value twice. -/
theorem nodup_of_mem_support_drawUntil (accept : S → Bool) (n : ℕ) :
    ∀ (r : ℕ) (l : List S), l.length = n → l.Nodup → ∀ d ∈ support (drawUntil accept r l),
      d.Nodup := fun r l _ hnd d hd =>
  have ⟨_, hperm, hsub⟩ := subperm_of_mem_support_drawUntil accept r l d hd
  hperm.nodup_iff.mp (hsub.nodup hnd)

/-- The loop collects `min r (accepting values in the pool)` of them: it stops either because it
has enough or because the pool ran out. -/
theorem countP_of_mem_support_drawUntil (accept : S → Bool) (n : ℕ) :
    ∀ (r : ℕ) (l : List S), l.length = n → ∀ d ∈ support (drawUntil accept r l),
      d.countP accept = min r (l.countP accept) := by
  rintro r l -
  induction r, l using drawUntil.induct accept with
  | case1 | case2 => simp
  | case3 r x xs ih =>
      intro d hd
      obtain ⟨i, hd, hrest⟩ := (mem_support_drawUntil_cons_iff accept r x xs).mp hd
      have hcount := ih i _ hrest
      have hi : (i : ℕ) < (x :: xs).length := i.isLt
      rw [hd]
      cases hacc : accept (x :: xs)[(i : ℕ)] with
      | false => grind [List.countP_eraseIdx_of_neg hi hacc]
      | true => grind [List.countP_eraseIdx_of_pos hi hacc]

/-! ## Expected number of draws -/

private theorem sum_map_ite (l : List S) (p : S → Bool) (a b : ℝ≥0∞) :
    (l.map fun x => if p x then a else b).sum
      = (l.countP p : ℝ≥0∞) * a + (l.countP (fun x => !p x) : ℝ≥0∞) * b := by
  induction l with
  | nil => simp
  | cons x xs ih => cases hx : p x <;> simp [ih, hx] <;> ring

private theorem sum_fin_ite (l : List S) (p : S → Bool) (a b : ℝ≥0∞) :
    ∑ i : Fin l.length, (if p l[(i : ℕ)] then a else b)
      = (l.countP p : ℝ≥0∞) * a + (l.countP (fun x => !p x) : ℝ≥0∞) * b := by
  rw [← sum_map_ite, ← List.sum_ofFn, List.ofFn_getElem_eq_map l fun y => if p y then a else b]

/-- The loop's expected number of draws is the negative hypergeometric expectation at the pool's
size and accepting count. -/
theorem lintegral_evalDist_length_drawUntil (accept : S → Bool) (n : ℕ) :
    ∀ (r : ℕ) (l : List S), l.length = n →
      (∫⁻ n, (n : ENNReal) ∂𝒟[List.length <$> drawUntil accept r l])
        = NegHypergeom.expectedDraws n (l.countP accept) r := by
  rintro r l rfl
  induction r, l using drawUntil.induct accept with
  | case1 | case2 => simp
  | case3 r x xs ih =>
      -- Drawing at index `i` leaves a pool one shorter, with one fewer accepting value exactly
      -- when the drawn value accepted.
      have hstep (i : Fin (xs.length + 1)) :
          NegHypergeom.expectedDraws ((x :: xs).eraseIdx i).length
              (((x :: xs).eraseIdx i).countP accept)
              (if accept ((x :: xs)[(i : ℕ)]'i.isLt) then r else r + 1) =
            if accept ((x :: xs)[(i : ℕ)]'i.isLt) then
              NegHypergeom.expectedDraws xs.length ((x :: xs).countP accept - 1) r
            else NegHypergeom.expectedDraws xs.length ((x :: xs).countP accept) (r + 1) := by
        have hi : (i : ℕ) < (x :: xs).length := i.isLt
        rw [List.length_eraseIdx_of_lt hi]
        cases hacc : accept (x :: xs)[(i : ℕ)] with
        | false => simp [List.countP_eraseIdx_of_neg hi hacc]
        | true => simp [← List.countP_eraseIdx_of_pos hi hacc]
      have hB : xs.length + 1 - (x :: xs).countP accept = (x :: xs).countP (!accept ·) := by
        have := List.length_eq_countP_add_countP accept (l := x :: xs)
        simp only [List.length_cons, decide_not, Bool.decide_eq_true] at this
        omega
      simp only [dite_eq_ite] at ih
      rw [drawUntil_cons, map_bind, lintegral_evalDist_bind_of_discrete _ _ .of_discrete]
      simp only [lintegral_evalDist_length_cons_map, ih, hstep]
      rw [lintegral_add_right _ measurable_const, lintegral_evalDist_uniformFin,
        List.length_cons, NegHypergeom.expectedDraws_succ, hB]
      have h := sum_fin_ite (x :: xs) accept
        (NegHypergeom.expectedDraws xs.length ((x :: xs).countP accept - 1) r)
        (NegHypergeom.expectedDraws xs.length ((x :: xs).countP accept) (r + 1))
      simp only [List.length_cons] at h
      rw [h]
      simp only [lintegral_const, measure_univ, one_mul, div_eq_mul_inv]
      ring

/-- The closed-form bound on the loop's expected number of draws. Exhaustion is covered: when the
pool holds fewer than `r` accepting values the loop draws all of it, and the bound still holds. -/
theorem lintegral_evalDist_length_drawUntil_le (accept : S → Bool) (r : ℕ) (l : List S) :
    (∫⁻ n, (n : ENNReal) ∂𝒟[List.length <$> drawUntil accept r l])
      ≤ r * (l.length + 1) / (l.countP accept + 1) := by
  rw [lintegral_evalDist_length_drawUntil accept l.length r l rfl]
  exact NegHypergeom.expectedDraws_le List.countP_le_length

end ProbComp
