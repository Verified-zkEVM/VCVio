/-
Copyright (c) 2026 zkSecurity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kobi Gurkan, Quang Dao
-/

module
public import VCVio.CryptoFoundations.GroupModel.LinearFunctional.Weights
public import VCVio.Schemes.OOPS.Basic
public import VCVio.Schemes.OOPS.Unforgeability
import Mathlib.LinearAlgebra.Lagrange

/-! # OOPS linear-functional weights

OOPS instantiates the shared linear-functional reduction with monomial weights `wⱼ(m) = mʲ`.
The Vandermonde argument supplies a coordinate where the forgery functional is nonzero.
-/

public section

open GroupModel.LinearFunctional Finset

namespace OOPS

variable {F T : Type} {d : ℕ}

/-- Full multi-topic OOPS weight family.  A base coordinate contributes only to messages carrying
the same topic. -/
@[expose] def weight [MonoidWithZero F] [DecidableEq T]
    (d : ℕ) : (T × Fin (d + 1)) → (F × T) → F := fun b mt =>
  if b.1 = mt.2 then mt.1 ^ (b.2 : ℕ) else 0

/-- Multi-topic Vandermonde non-degeneracy.  The transcript may contain arbitrary signing queries
on other topics and repeated queries on the target topic.  The sole degree condition is the
degree rule `OOPS.Admissible`: at most `d` distinct scalar messages are queried on the eventual
forgery topic. -/
theorem exists_gapCoeff_ne_zero [Field F] [DecidableEq F] [DecidableEq T]
    {Q : ℕ} (v : Fin Q → F × T) (mstar : F × T)
    (xi : Fin Q → F) (hcard : OOPS.Admissible d mstar (List.ofFn v))
    (hfresh : ∀ q, mstar ≠ v q) :
    ∃ j : Fin (d + 1),
      gapCoeff (weight (F := F) d) mstar v xi (mstar.2, j) ≠ 0 := by
  classical
  let signed := (((List.ofFn v).filter fun q => q.2 = mstar.2).map Prod.fst).toFinset
  let R : Polynomial F := Lagrange.nodal signed id
  have hRdeg : R.natDegree ≤ d := Lagrange.natDegree_nodal.trans_le hcard
  have hRstar : R.eval mstar.1 ≠ 0 := by
    refine Lagrange.eval_nodal_not_at_node fun m hm heq => ?_
    have hmstar : mstar.1 ∈ signed := heq ▸ hm
    obtain ⟨p, hp, hpval⟩ := List.mem_map.mp (List.mem_toFinset.mp hmstar)
    obtain ⟨hpv, htopic⟩ := List.mem_filter.mp hp
    obtain ⟨q, rfl⟩ := List.mem_ofFn.mp hpv
    exact hfresh q (Prod.ext hpval.symm (of_decide_eq_true htopic).symm)
  have hquery :
      ∑ q, xi q * (if mstar.2 = (v q).2 then R.eval (v q).1 else 0) = 0 := by
    refine Finset.sum_eq_zero fun q _ => ?_
    by_cases ht : mstar.2 = (v q).2
    · have hm : (v q).1 ∈ signed := List.mem_toFinset.mpr <| List.mem_map.mpr
        ⟨v q, List.mem_filter.mpr ⟨List.mem_ofFn.mpr ⟨q, rfl⟩, decide_eq_true ht.symm⟩, rfl⟩
      have hRq : R.eval (v q).1 = 0 := Lagrange.eval_nodal_at_node (v := id) hm
      simp [ht, hRq]
    · simp [ht]
  by_contra hnonzero
  push Not at hnonzero
  have hev : ∀ x : F, R.eval x = ∑ j : Fin (d + 1), R.coeff j * x ^ (j : ℕ) := by
    intro x
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hRdeg),
      Finset.sum_range fun j => R.coeff j * x ^ j]
  have hswap :
      ∑ q, xi q *
          (if mstar.2 = (v q).2
            then ∑ j : Fin (d + 1), R.coeff j * (v q).1 ^ (j : ℕ) else 0)
        = ∑ j : Fin (d + 1), R.coeff j *
            (∑ q, xi q *
              (if mstar.2 = (v q).2 then (v q).1 ^ (j : ℕ) else 0)) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ => by
      by_cases ht : mstar.2 = (v q).2
      · simp only [ite_eq_left ht, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      · simp [ht]
  have heval : R.eval mstar.1 =
      ∑ q, xi q * (if mstar.2 = (v q).2 then R.eval (v q).1 else 0) := by
    simp only [hev]
    rw [hswap]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj := hnonzero j
    simp only [gapCoeff, weight, ite_eq_left, sub_eq_zero] at hj
    rw [hj]
  exact hRstar (heval.trans hquery)

end OOPS
