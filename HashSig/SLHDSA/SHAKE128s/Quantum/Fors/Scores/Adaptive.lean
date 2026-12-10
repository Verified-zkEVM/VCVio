/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Digests.ForsCoverage
public import HashSig.SLHDSA.SHAKE128s.Proof.Hashing
public import VCVio.Quantum.Oracle.Compressed.CellRead

/-!
# An honest digest read in the adaptive FORS game

The signer decompresses its selected cell, reads the answer and recompresses the cell
(`Quantum.readBranch`). Its parsed digest discloses fourteen leaves at one FORS instance
(`disclose`). The incoming joint state splits into one cell vector per workspace coordinate and
assignment of the other database cells (`fibre`), and `sum_filled` counts the filled-cell mass
that a uniformly chosen signing address meets.
-/

public section

open Quantum

namespace SLHDSA.SHAKE128s.AdaptiveFors

open ForsCoverage

/-- Add all fourteen revealed leaves at the signing digest's actual instance. -/
def disclose (d : Disclosures) (v : View) : Disclosures := fun i j =>
  if i = v.1 then insert (v.2 j) (d i j) else d i j

/-- A disclosure inserts the revealed leaf at the signing instance and leaves every other
instance unchanged. -/
theorem disclose_apply (d : Disclosures) (v : View) (i : Instance) (j : Tree) :
    disclose d v i j = if i = v.1 then insert (v.2 j) (d i j) else d i j := by
  rw [disclose]

/-- A disclosure leaves the ledger of every other instance unchanged. -/
theorem disclose_apply_of_ne {i : Instance} {v : View} (h : i ≠ v.1) (d : Disclosures) :
    disclose d v i = d i := by
  funext j
  simp [disclose_apply, h]

/-- Disclosing another signature preserves each covered candidate. -/
theorem covered_disclose {d : Disclosures} {v : View} (s : View) (h : Covered d v) :
    Covered (disclose d s) v := by
  intro j
  unfold disclose
  split_ifs
  · exact Finset.mem_insert_of_mem (h j)
  · exact h j

variable {X Y E R : Type} [DecidableEq X]

/-- All database cells apart from the classical signing address. -/
abbrev Rest (a : X) := {i : X // i ≠ a} → Option Y

/-- Incoming amplitudes for one fixed private-workspace coordinate and one assignment of
every cell except the signer's. No measurement is performed in this decomposition. -/
def fibre (ψ : E → Database X Y → ℂ) (e : E) (a : X) (t : Rest (Y := Y) a) : Option Y → ℂ :=
  fun u => ψ e ((Equiv.funSplitAt a (Option Y)).symm (u, t))

/-- Reindexing the unchanged database cells shows exactly how much filled-cell mass a uniformly
chosen signing address encounters in an arbitrary prior state. -/
theorem sum_filled [Fintype X] [Fintype Y] [Fintype R] (ψ : E → Database X Y → ℂ) (e : E)
    (addr : R → X) :
    ∑ r, ∑ t : Rest (Y := Y) (addr r), ∑ y : Y, ‖fibre ψ e (addr r) t (some y)‖ ^ 2 =
      ∑ D : Database X Y, ((Finset.univ.filter fun r => (D (addr r)).isSome).card : ℝ) *
        ‖ψ e D‖ ^ 2 := by
  classical
  have hr (r : R) : ∑ t : Rest (Y := Y) (addr r), ∑ y : Y, ‖fibre ψ e (addr r) t (some y)‖ ^ 2 =
      ∑ D : Database X Y, if (D (addr r)).isSome then ‖ψ e D‖ ^ 2 else 0 := by
    let eqv := Equiv.funSplitAt (addr r) (Option Y)
    rw [← eqv.symm.sum_comp, Fintype.sum_prod_type_right]
    apply Finset.sum_congr rfl
    intro t _
    have hu (u : Option Y) : eqv.symm (u, t) (addr r) = u :=
      congrArg Prod.fst (eqv.apply_symm_apply (u, t))
    simp only [Fintype.sum_option, hu, Option.isSome_none, Option.isSome_some, Bool.false_eq_true,
      ite_false, ite_true, zero_add]
    rfl
  simp_rw [hr]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro D _
  simp

end SLHDSA.SHAKE128s.AdaptiveFors
