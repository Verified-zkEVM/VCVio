/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import VCVio.CryptoFoundations.HardnessAssumptions.DiscreteLogRelation
public import VCVio.CryptoFoundations.GroupModel.GenericHardness

/-!
# Generic hardness of discrete-log relations

A generic adversary receives the `FinEnum.card ι` challenge elements as its initial table, in the
order of the enumeration of `ι` (`DiscreteLogRelation.Adversary.ofGeneric`). With at most `q`
group operations, its relation-finding probability in the plain experiment is at most
`((q + FinEnum.card ι + 1).choose 2 + 1) / |F|`
(`DiscreteLogRelation.plainExperiment_ofGeneric_le`). The master bound T3 compares the
hidden-point run directly with the exact symbolic run; a nonzero output coefficient vector then
defines a nonzero linear polynomial, bounded by Schwartz–Zippel. No reduction cost certificate is
needed. `DiscreteLogRelation.plainExperiment_ofGeneric_le_transfer` gives a weaker bound
through the reduction to DLog, written as a generic program with a cost certificate.

The bound depends on the basis cardinality: free equality tests among the given elements reveal
relations on collisions. The generator is not an additional initial table entry.
-/

public section

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace DiscreteLogRelation

open GroupModel

variable {F G ι : Type}

/-- Interpret a generic coefficient-valued computation on the table of supplied group elements.
Handle `j` holds the basis element at position `j` of the enumeration `FinEnum.equiv`, so a
generic adversary knows which handle holds which basis element. The table contains exactly
`FinEnum.card ι` entries, without an additional generator entry. -/
@[expose] def Adversary.ofGeneric [FinEnum ι] [CommSemiring F]
    [AddCommMonoid G] [Module F G] [DecidableEq G]
    (A : OracleComp (genSpec F groupSig) (ι → F)) : Adversary F G ι unifSpec :=
  fun xs => Prod.fst <$> runGen (Model.group G) (fun _ => id) A
    (fun _ => List.ofFn (xs ∘ FinEnum.equiv.symm))

/-- A generic relation adversary given a finite basis and at most `q` group operations
succeeds with probability at most `((q + FinEnum.card ι + 1).choose 2 + 1) / |F|`. Equality queries
are free, and handles outside the table retain the ordinary zero-default semantics. -/
theorem plainExperiment_ofGeneric_le [FinEnum ι]
    [Field F] [Fintype F] [DecidableEq F] [SampleableType F]
    [AddCommGroup G] [Module F G] [DecidableEq G]
    (g : G) (hg : g ≠ 0) (A : OracleComp (genSpec F groupSig) (ι → F))
    (q : ℕ) (hq : IsQueryBoundP A (fun i => isGroupOp i = true) q) :
    Pr{let b ← plainExperiment g (Adversary.ofGeneric (G := G) A)}[b = true] ≤
      (((q + FinEnum.card ι + 1).choose 2 + 1 : ℕ) : ℝ≥0∞) / Fintype.card F := by
  classical
  let tbl : Tbl (fun _ : Unit => MvPolynomial ι F) :=
    fun _ => List.ofFn (MvPolynomial.X ∘ FinEnum.equiv.symm)
  have hr (x : ι → F) :
      runGen (Model.group G) (fun _ => id) A
        (fun _ => List.ofFn (fun j => x (FinEnum.equiv.symm j) • g)) =
        Prod.map id (mapTbl (fun _ => evalAt g x)) <$>
          runGen (symbolic F groupSig ι) (fun _ p => MvPolynomial.eval x p) A tbl := by
    refine (congrArg _ (funext fun _ => ?_)).trans (runGen_group_mapTbl_evalAt g hg _ A tbl)
    simp [mapTbl, tbl, evalAt_apply, Function.comp_def]
  have he : Pr{let b ← plainExperiment g (Adversary.ofGeneric (G := G) A)}[b = true] =
      Pr{let x ← $ᵗ (ι → F); let z ← (runGen (symbolic F groupSig ι)
        (fun _ p => MvPolynomial.eval x p) A tbl)}[z.1 ≠ 0 ∧ ∑ i, z.1 i * x i = 0] := by
    simp only [plainExperiment, Adversary.ofGeneric, experiment, plainAdversary, StateT.run'_eq,
      map_run_plainImpl, Function.comp_def, hr, prEvent_norm, decide_eq_true_eq, Prod.map, id_eq,
      smul_smul, ← Finset.sum_smul, smul_eq_zero, hg, or_false]
  rw [he]
  have hroot {d : ℕ} (f : MvPolynomial ι F) (hf : f ≠ 0) (hd : f.totalDegree ≤ d) :=
    prEvent_eval_eq_zero_univ_le_div f hf hd
  refine (prEvent_runGen_symbolic_le_add_of_polynomial ($ᵗ (ι → F))
    (degreeClosed_discreteSig (fun _ : Unit => 1)) (fun _ => hroot) A
    (fun s => hq.appendsTo s) tbl (by simp [DegreeLE, tbl])
    (fun z => ∑ i, MvPolynomial.C (z.1 i) * MvPolynomial.X i) 1
    (fun z _ => totalDegree_sum_C_mul_X_le_one z.1) _
    (fun x z _ he => ⟨sum_C_mul_X_ne_zero z.1 he.1, by simpa using he.2⟩) hroot).trans_eq ?_
  simp only [Finset.univ_unique, Finset.sum_singleton, tbl, List.length_ofFn,
    Nat.add_comm (FinEnum.card ι) q]
  push_cast [div_eq_mul_inv]
  ring

end DiscreteLogRelation
