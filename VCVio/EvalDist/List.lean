/-
Copyright (c) 2024 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma, Quang Dao
-/

module
public import VCVio.EvalDist.Defs.Support.Failure
public import VCVio.EvalDist.Monad.Seq

/-!
# Support of computations with lists and vectors

The support of `cons <$> mx <*> my` for lists and vectors, the length of the lists that
`List.mapM` can return, and the entries of the vectors that `Vector.mapM` can return. The lemmas
hold in any monad `m` with `[LawfulMonad m] [MonadAttach m] [ExactMonadAttach m]`.

Support and finite support are `support` and `finSupport` from
`VCVio/EvalDist/Defs/Support.lean`: the set of values a computation can return, given by
`MonadAttach m`, and the same set as a `Finset`, given by `HasEvalFinset m`.

## Main statements

* `List.length_of_mem_support_mapM`: every list that `l.mapM f` can return has the length of
  `l`.
* `Vector.support_mapM_index`: entry `i` of a vector that `xs.mapM f` can return is a possible
  output of `f xs[i]`.
-/

@[expose] public section

universe u v w

variable {α β γ : Type v} {m : Type _ → Type _} [Monad m]

open List

/-! ## Support of `cons` -/

section support

variable [MonadAttach m] [ExactMonadAttach m]

lemma cons_mem_support_seq_map_cons_iff [LawfulMonad m]
    (mx : m α) (my : m (List α)) (x : α) (xs : List α) :
    x :: xs ∈ support (cons <$> mx <*> my) ↔ x ∈ support mx ∧ xs ∈ support my := by
  rw [support_seq_map_eq_image2, Set.mem_image2_iff injective2_cons]

lemma cons_mem_finSupport_seq_map_cons_iff [LawfulMonad m] [HasEvalFinset m] [DecidableEq α]
    (mx : m α) (my : m (List α)) (x : α) (xs : List α) :
    x :: xs ∈ finSupport (cons <$> mx <*> my) ↔
      x ∈ finSupport mx ∧ xs ∈ finSupport my := by
  simpa only [mem_finSupport_iff_mem_support] using cons_mem_support_seq_map_cons_iff mx my x xs

lemma support_seq_map_vector_cons {n : ℕ} (mx : m α) (my : m (List.Vector α n))
    [LawfulMonad m] :
    support ((· ::ᵥ ·) <$> mx <*> my) =
    {xs | xs.head ∈ support mx ∧ xs.tail ∈ support my} := by
  ext xs
  simp only [support_seq_map_eq_image2, Set.mem_image2, Set.mem_ofPred_eq]
  exact ⟨fun ⟨a, ha, b, hb, h⟩ => h ▸ ⟨by simpa using ha, by simpa using hb⟩,
    fun ⟨hh, ht⟩ => ⟨xs.head, hh, xs.tail, ht, xs.cons_head_tail⟩⟩

end support

/-- Every list in the support of `l.mapM f` has the length of `l`. -/
theorem List.length_of_mem_support_mapM [LawfulMonad m]
    [MonadAttach m] [ExactMonadAttach m] (f : α → m β)
    (l : List α) (xs : List β) (hx : xs ∈ support (l.mapM f)) :
    xs.length = l.length := by
  induction l generalizing xs with grind

section VectorMapM

/-- If `v` is in the support of `xs.mapM f`, then each entry `v[i]` is in the support of
`f xs[i]`. -/
lemma Vector.support_mapM_index
    {m : Type u → Type v} [Monad m] [LawfulMonad m]
    [MonadAttach m] [ExactMonadAttach m]
    {α β : Type u} {L : ℕ} (xs : _root_.Vector β L) (f : β → m α)
    {v : _root_.Vector α L} (hv : v ∈ support (xs.mapM f)) (i : Fin L) :
    v[i] ∈ support (f xs[i]) := by
  induction L with
  | zero => exact i.elim0
  | succ L ih =>
      obtain ⟨xs, x, rfl⟩ := xs.exists_push
      obtain ⟨v, y, rfl⟩ := v.exists_push
      have hsingle : (#v[x]).mapM f = (fun last ↦ #v[last]) <$> f x :=
        Vector.map_toArray_inj.mp (by simp)
      have hpush : (xs.push x).mapM f = do return (← xs.mapM f).push (← f x) := by
        rw [← Vector.append_singleton, Vector.mapM_append, hsingle]
        simp
      simp only [hpush, mem_support_bind_iff, mem_support_pure_iff, Vector.push_eq_push] at hv
      obtain ⟨ys, hys, last, hlast, rfl, rfl⟩ := hv
      refine i.lastCases ?_ fun i ↦ ?_
      · simpa using hlast
      · simpa using ih xs hys i

end VectorMapM
