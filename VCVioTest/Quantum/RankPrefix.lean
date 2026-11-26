/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.Quantum.Comp.RankPrefix

/-!
# Query ranks with an unselected call

An unselected call has two outcomes. The next selected query is at rank zero,
and its unreleased arrival retains exactly half the incoming matrix.
-/

public section

open Quantum Matrix

namespace Quantum.RankPrefix.Tests

private abbrev spec : QuantumOracleSpec where
  Port := Bool
  In _ := QReg.of Unit
  Out _ := QReg.of Unit
  Result _ := Bool

private abbrev W : QReg := QReg.of (Unit × Unit)

private noncomputable def program : QuantumComp LocalSig.instruments.{0} spec (fun _ => Unit) W :=
  .queryBind false (QReg.of Unit) (Equiv.refl _) fun _ =>
    .queryBind true (QReg.of Unit) (Equiv.refl _) fun _ => .pure ()

private noncomputable def queryStep {A : QReg} (i : spec.Port) (E : QReg)
    (e : A ≃ spec.In i × E) (_ : Bool) :
    SubInstrument (A × Unit) ((spec.Out i × E) × Unit) Bool :=
  (SubInstrument.relabel (e.prodCongr (Equiv.refl Unit))).bind fun _ =>
    SubInstrument.uniform Bool _

/-- The release flag can become true on either oracle outcome. -/
def advance (_ : Bool) (r h : Bool) : Bool := h || r

private noncomputable def rankInstrument (n : ℕ) :
    QuantumComp.ArrivalInstrument (spec := spec) (H := Bool) W (QReg.of Unit) :=
  QuantumComp.rankPrefix (L := LocalSig.instruments.{0}) (QReg.of Unit) id (fun _ _ h => h) advance
    (fun o _ => (LocalSig.Interp.instruments o).frame Unit) queryStep program false n

private noncomputable def arrival : QueryArrival spec Bool :=
  ⟨false, W, true, QReg.of Unit, Equiv.refl _⟩

/-- The unselected call spends zero rank. At the first selected call the unreleased
outcome has exactly half the incoming matrix. -/
example (M : Matrix ((Unit × Unit) × Unit) ((Unit × Unit) × Unit) ℂ) :
    (rankInstrument 0).branch arrival M = (2 : ℂ)⁻¹ • M := by
  classical
  unfold rankInstrument program arrival
  rw [QuantumComp.rankPrefix_queryBind]
  simp only [id_eq, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, Nat.sub_zero]
  rw [DSubInstrument.branch_bind_apply, tsum_fintype, Fintype.univ_bool, Finset.sum_insert,
    Finset.sum_singleton]
  · simp only [QuantumComp.rankPrefix_queryBind, id_eq, Bool.true_and, beq_self_eq_true,
      ↓reduceIte, advance, Bool.false_or]
    rw [DSubInstrument.branch_ret_self,
      DSubInstrument.branch_ret_of_ne _ (by
        intro h
        have hh := congrArg QueryArrival.history h
        change false = true at hh
        contradiction)]
    simp only [LinearMap.id_apply, LinearMap.zero_apply, zero_add]
    unfold queryStep
    rw [DSubInstrument.branch_bind_apply, tsum_fintype, Fintype.sum_unique,
      SubInstrument.branch_relabel, SubInstrument.branch_uniform_apply]
    have he : (Equiv.refl (Unit × Unit)).prodCongr (Equiv.refl Unit) = Equiv.refl _ := by
      ext x
    rw [he]
    simp
  · decide

/-- The second selected rank has no branch, although both oracle calls were executed. -/
example : rankInstrument 1 = DSubInstrument.fail := by
  unfold rankInstrument
  apply QuantumComp.rankPrefix_eq_fail_of_queryBoundAt (port := true) (q := 1)
    (selects := fun i => Iff.rfl) (past := le_rfl)
  simp [program, QuantumComp.isQueryBoundAt_queryBind_iff, QuantumComp.isQueryBoundAt_pure]

end Quantum.RankPrefix.Tests
