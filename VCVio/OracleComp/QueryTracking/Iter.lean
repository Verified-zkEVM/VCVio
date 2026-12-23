/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
public import VCVio.OracleComp.QueryTracking.QueryBound
public import VCVio.OracleComp.Constructions.Replicate.Basic
public import VCVio.OracleComp.Constructions.ReplicateMeasure
import PolyFun.PFunctor.Free.Cost.Loops

/-!
# Query Bounds for Iteration Constructs

This file proves that the query bounds `OracleComp.IsTotalQueryBound`, `OracleComp.IsQueryBoundP`
and `OracleComp.IsPerIndexQueryBound` (defined in `QueryTracking/QueryBound/Basic.lean`) carry
over to the loops `OracleComp.replicate`, `OracleComp.replicateTR`, `List.mapM` and `List.foldlM`.
A loop makes at most the sum of the queries of its iterations: `n` copies of a body with bound `k`
have bound `n * k`, and a loop over a list has the sum of the bounds of the iterations.

For `replicate n oa` with `0 < n`, the total and predicate bounds are exact: the loop has bound
`n * k` if and only if the body has bound `k`. This needs nonempty answer types. In the reverse
direction, repeating one completed path of the body `n` times gives a path of the loop with `n`
times its charge. For `List.mapM` and `List.foldlM` the body can change between iterations, and
the file proves only the forward bounds.

## Main statements

* `OracleComp.isTotalQueryBound_replicate`, `OracleComp.isQueryBoundP_replicate`,
  `OracleComp.isPerIndexQueryBound_replicate`: a body bound `k` gives the bound `n * k` (or
  `n • qb`) for `replicate n oa`.
* `OracleComp.isTotalQueryBound_replicate_iff`, `OracleComp.isQueryBoundP_replicate_iff`: for
  `0 < n`, `replicate n oa` has bound `n * k` exactly when `oa` has bound `k`. The `replicateTR`
  versions follow from `OracleComp.replicateTR_eq_replicate`.
* `OracleComp.isTotalQueryBound_listMapM`, `OracleComp.isTotalQueryBound_listFoldlM` and their
  `IsQueryBoundP` and `IsPerIndexQueryBound` versions: a loop over `xs` has the sum over `xs` of
  the bounds of its iterations.
-/

@[expose] public section

open OracleSpec

universe u v

namespace OracleComp

variable {ι : Type u} {spec : OracleSpec ι} {α β : Type u}

/-! ### Forward `replicate` bounds -/

lemma isTotalQueryBound_replicate {oa : OracleComp spec α} {k : ℕ}
    (h : IsTotalQueryBound oa k) (n : ℕ) :
    IsTotalQueryBound (oa.replicate n) (n * k) := by
  induction n with
  | zero => rw [replicate_zero, Nat.zero_mul]; exact isTotalQueryBound_pure _ _
  | succ n ih =>
      rw [replicate_succ_bind, Nat.succ_mul, Nat.add_comm (n * k) k]
      refine isTotalQueryBound_bind h fun x => ?_
      have hrest : IsTotalQueryBound (oa.replicate n >>= fun xs => pure (x :: xs))
          (n * k + 0) :=
        isTotalQueryBound_bind ih fun _ => isTotalQueryBound_pure _ _
      simpa using hrest

lemma isQueryBoundP_replicate {oa : OracleComp spec α} {p : ι → Prop}
    [DecidablePred p] {k : ℕ}
    (h : IsQueryBoundP oa p k) (n : ℕ) :
    IsQueryBoundP (oa.replicate n) p (n * k) := by
  induction n with
  | zero => rw [replicate_zero, Nat.zero_mul]; exact isQueryBoundP_pure _ _ _
  | succ n ih =>
      rw [replicate_succ_bind, Nat.succ_mul, Nat.add_comm (n * k) k]
      refine isQueryBoundP_bind h fun x _ => ?_
      rwa [bind_pure_comp, isQueryBoundP_map_iff]

lemma isPerIndexQueryBound_replicate [DecidableEq ι]
    {oa : OracleComp spec α} {qb : ι → ℕ}
    (h : IsPerIndexQueryBound oa qb) (n : ℕ) :
    IsPerIndexQueryBound (oa.replicate n) (n • qb) := by
  induction n with
  | zero => rw [replicate_zero, zero_nsmul]; exact isPerIndexQueryBound_pure _ _
  | succ n ih =>
      rw [replicate_succ_bind, succ_nsmul, add_comm]
      refine isPerIndexQueryBound_bind h fun x => ?_
      rwa [bind_pure_comp, isPerIndexQueryBound_map_iff]

/-! ### Exact bounds for `replicate`

The loop bound `n * k` holds exactly when the body bound `k` holds. For the reverse direction, a
completed path of `oa` repeated `n` times is a path of `replicate n oa` with `n` times the charge;
dividing the loop bound by `n` bounds the charge of every path of the body. -/

open PFunctor.FreeM in
/-- Repeating a completed path of the body gives a path of the loop with `n` times its charge. -/
private lemma exists_path_replicate (c : ι → ℕ) {oa : OracleComp spec α} (p : Path oa) (n : ℕ) :
    ∃ q : Path (oa.replicate n), Path.charge c (oa.replicate n) q = n * Path.charge c oa p := by
  induction n with
  | zero => exact ⟨PUnit.unit, (Nat.zero_mul _).symm⟩
  | succ n ih =>
      obtain ⟨q, hq⟩ := ih
      rw [replicate_succ_bind]
      refine ⟨Path.joinBind oa _ p
        (Path.joinBind _ (fun _ => PFunctor.FreeM.pure _) q PUnit.unit), ?_⟩
      refine (Path.charge_joinBind _ _ _ _).trans ?_
      refine (congrArg (_ + ·) (Path.charge_joinBind _ _ _ _)).trans ?_
      rw [hq, Nat.succ_mul, Nat.add_comm]
      rfl

open PFunctor.FreeM in
private lemma isChargeBound_of_replicate [∀ t, Nonempty (spec.Range t)] {c : ι → ℕ}
    {oa : OracleComp spec α} {n k : ℕ} (hn : 0 < n)
    (h : (oa.replicate n).IsChargeBound c (n * k)) : oa.IsChargeBound c k := by
  refine Path.isChargeBound_of_forall_charge_le (programProgress_of_nonempty oa) fun p => ?_
  obtain ⟨q, hq⟩ := exists_path_replicate c p n
  have := Path.charge_le_of_isChargeBound h q
  rw [zero_add, hq] at this
  simpa using Nat.le_of_mul_le_mul_left this hn

/-- For `0 < n`, `replicate n oa` makes at most `n * k` queries exactly when `oa` makes at most
`k`. Every answer type must be nonempty. -/
theorem isTotalQueryBound_replicate_iff [∀ t, Nonempty (spec.Range t)]
    {oa : OracleComp spec α} {n k : ℕ} (hn : 0 < n) :
    IsTotalQueryBound (oa.replicate n) (n * k) ↔ IsTotalQueryBound oa k :=
  ⟨isChargeBound_of_replicate hn, fun h => isTotalQueryBound_replicate h n⟩

/-- For `0 < n`, `replicate n oa` makes at most `n * k` queries satisfying `p` exactly when `oa`
makes at most `k`. Every answer type must be nonempty. -/
theorem isQueryBoundP_replicate_iff [∀ t, Nonempty (spec.Range t)]
    {oa : OracleComp spec α} {p : ι → Prop} [DecidablePred p] {n k : ℕ} (hn : 0 < n) :
    IsQueryBoundP (oa.replicate n) p (n * k) ↔ IsQueryBoundP oa p k :=
  ⟨isChargeBound_of_replicate hn, fun h => isQueryBoundP_replicate h n⟩

/-! ### `replicateTR` corollaries -/

lemma isTotalQueryBound_replicateTR {oa : OracleComp spec α} {k : ℕ}
    (h : IsTotalQueryBound oa k) (n : ℕ) :
    IsTotalQueryBound (oa.replicateTR n) (n * k) := by
  rw [replicateTR_eq_replicate]; exact isTotalQueryBound_replicate h n

lemma isQueryBoundP_replicateTR {oa : OracleComp spec α} {p : ι → Prop}
    [DecidablePred p] {k : ℕ}
    (h : IsQueryBoundP oa p k) (n : ℕ) :
    IsQueryBoundP (oa.replicateTR n) p (n * k) := by
  rw [replicateTR_eq_replicate]; exact isQueryBoundP_replicate h n

lemma isPerIndexQueryBound_replicateTR [DecidableEq ι]
    {oa : OracleComp spec α} {qb : ι → ℕ}
    (h : IsPerIndexQueryBound oa qb) (n : ℕ) :
    IsPerIndexQueryBound (oa.replicateTR n) (n • qb) := by
  rw [replicateTR_eq_replicate]; exact isPerIndexQueryBound_replicate h n

/-- `isTotalQueryBound_replicate_iff` for the tail-recursive `replicateTR`. -/
theorem isTotalQueryBound_replicateTR_iff [∀ t, Nonempty (spec.Range t)]
    {oa : OracleComp spec α} {n k : ℕ} (hn : 0 < n) :
    IsTotalQueryBound (oa.replicateTR n) (n * k) ↔ IsTotalQueryBound oa k := by
  rw [replicateTR_eq_replicate]; exact isTotalQueryBound_replicate_iff hn

/-- `isQueryBoundP_replicate_iff` for the tail-recursive `replicateTR`. -/
theorem isQueryBoundP_replicateTR_iff [∀ t, Nonempty (spec.Range t)]
    {oa : OracleComp spec α} {p : ι → Prop} [DecidablePred p] {n k : ℕ} (hn : 0 < n) :
    IsQueryBoundP (oa.replicateTR n) p (n * k) ↔ IsQueryBoundP oa p k := by
  rw [replicateTR_eq_replicate]; exact isQueryBoundP_replicate_iff hn

/-! ### `List.mapM` and `List.foldlM` (forward only) -/

lemma isTotalQueryBound_listMapM
    {f : α → OracleComp spec β} {k : α → ℕ}
    (h : ∀ x, IsTotalQueryBound (f x) (k x)) (xs : List α) :
    IsTotalQueryBound (xs.mapM f) ((xs.map k).sum) := by
  induction xs with
  | nil =>
      change IsTotalQueryBound (pure ([] : List β) : OracleComp spec _) 0
      exact isTotalQueryBound_pure _ _
  | cons a xs ih =>
      rw [List.mapM_cons, List.map_cons, List.sum_cons]
      refine isTotalQueryBound_bind (h a) fun y => ?_
      have hrest : IsTotalQueryBound (xs.mapM f >>= fun ys => pure (y :: ys))
          ((xs.map k).sum + 0) :=
        isTotalQueryBound_bind ih fun _ => isTotalQueryBound_pure _ _
      simpa using hrest

lemma isTotalQueryBound_listMapM_const
    {f : α → OracleComp spec β} {k : ℕ}
    (h : ∀ x, IsTotalQueryBound (f x) k) (xs : List α) :
    IsTotalQueryBound (xs.mapM f) (xs.length * k) := by
  have := isTotalQueryBound_listMapM h xs
  rwa [show (xs.map fun _ => k).sum = xs.length * k by
    rw [List.map_const', List.sum_replicate, smul_eq_mul]] at this

lemma isTotalQueryBound_listFoldlM
    {f : β → α → OracleComp spec β} {k : α → ℕ}
    (h : ∀ b x, IsTotalQueryBound (f b x) (k x)) (b₀ : β) (xs : List α) :
    IsTotalQueryBound (xs.foldlM f b₀) ((xs.map k).sum) := by
  induction xs generalizing b₀ with
  | nil =>
      change IsTotalQueryBound (pure b₀ : OracleComp spec _) 0
      exact isTotalQueryBound_pure _ _
  | cons a xs ih =>
      rw [List.foldlM_cons, List.map_cons, List.sum_cons]
      exact isTotalQueryBound_bind (h b₀ a) fun b' => ih b'

lemma isQueryBoundP_listMapM
    {f : α → OracleComp spec β} {p : ι → Prop} [DecidablePred p] {k : α → ℕ}
    (h : ∀ x, IsQueryBoundP (f x) p (k x)) (xs : List α) :
    IsQueryBoundP (xs.mapM f) p ((xs.map k).sum) := by
  induction xs with
  | nil => simp [List.mapM_nil]
  | cons a xs ih =>
      rw [List.mapM_cons, List.map_cons, List.sum_cons]
      refine isQueryBoundP_bind (h a) fun y _ => ?_
      rwa [bind_pure_comp, isQueryBoundP_map_iff]

lemma isQueryBoundP_listMapM_const
    {f : α → OracleComp spec β} {p : ι → Prop} [DecidablePred p] {k : ℕ}
    (h : ∀ x, IsQueryBoundP (f x) p k) (xs : List α) :
    IsQueryBoundP (xs.mapM f) p (xs.length * k) := by
  have := isQueryBoundP_listMapM h xs
  rwa [show (xs.map fun _ => k).sum = xs.length * k by
    rw [List.map_const', List.sum_replicate, smul_eq_mul]] at this

lemma isQueryBoundP_listFoldlM
    {f : β → α → OracleComp spec β} {p : ι → Prop} [DecidablePred p] {k : α → ℕ}
    (h : ∀ b x, IsQueryBoundP (f b x) p (k x)) (b₀ : β) (xs : List α) :
    IsQueryBoundP (xs.foldlM f b₀) p ((xs.map k).sum) := by
  induction xs generalizing b₀ with
  | nil => simp [List.foldlM_nil]
  | cons a xs ih =>
      rw [List.foldlM_cons, List.map_cons, List.sum_cons]
      exact isQueryBoundP_bind (h b₀ a) fun b' _ => ih b'

lemma isPerIndexQueryBound_listMapM [DecidableEq ι]
    {f : α → OracleComp spec β} {qb : α → ι → ℕ}
    (h : ∀ x, IsPerIndexQueryBound (f x) (qb x)) (xs : List α) :
    IsPerIndexQueryBound (xs.mapM f) ((xs.map qb).sum) := by
  induction xs with
  | nil => simp [List.mapM_nil]
  | cons a xs ih =>
      rw [List.mapM_cons, List.map_cons, List.sum_cons]
      refine isPerIndexQueryBound_bind (h a) fun y => ?_
      rwa [bind_pure_comp, isPerIndexQueryBound_map_iff]

lemma isPerIndexQueryBound_listMapM_const [DecidableEq ι]
    {f : α → OracleComp spec β} {qb : ι → ℕ}
    (h : ∀ x, IsPerIndexQueryBound (f x) qb) (xs : List α) :
    IsPerIndexQueryBound (xs.mapM f) (xs.length • qb) := by
  have := isPerIndexQueryBound_listMapM h xs
  rwa [show (xs.map fun _ => qb).sum = xs.length • qb by
    rw [List.map_const', List.sum_replicate]] at this

lemma isPerIndexQueryBound_listFoldlM [DecidableEq ι]
    {f : β → α → OracleComp spec β} {qb : α → ι → ℕ}
    (h : ∀ b x, IsPerIndexQueryBound (f b x) (qb x)) (b₀ : β) (xs : List α) :
    IsPerIndexQueryBound (xs.foldlM f b₀) ((xs.map qb).sum) := by
  induction xs generalizing b₀ with
  | nil => simp [List.foldlM_nil]
  | cons a xs ih =>
      rw [List.foldlM_cons, List.map_cons, List.sum_cons]
      exact isPerIndexQueryBound_bind (h b₀ a) fun b' => ih b'

end OracleComp
