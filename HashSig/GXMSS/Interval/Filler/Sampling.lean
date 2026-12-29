/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import HashSig.GXMSS.Interval.Filler.Basic
public import VCVio.EvalDist.Monad.Seq.Uniform

/-!
# Sampling the fillers one family at a time

`sampleTable f I` draws a uniform digest for each frontier node of family `f`, and `assemble`
combines a table for `f` with a table for the other family into the fillers of the whole frontier.
Drawing the two tables independently and assembling them has the distribution of `sampleFillers`
(`evalDist_assemble_sampleTable`).
-/

public section

namespace GXMSS.Interval.Filler

open GXMSS.IntervalMerkle

variable {H : Type} {h : ℕ}

/-- A uniform digest for each frontier node of one family. -/
@[expose] noncomputable def sampleTable [SampleableType H] (f : Family)
    (I : NonemptyInterval (Fin (2 ^ h))) :
    ProbComp (Target f I → H) := Fintype.mPi (fun _ : Target f I => $ᵗ H)

/-- `sampleTable` is uniform over all tables. -/
theorem evalDist_sampleTable [SampleableType H] (f : Family) (I : NonemptyInterval (Fin (2 ^ h)))
    [MeasurableSpace H] [MeasurableSingletonClass H] :
    𝒟[(sampleTable f I : ProbComp (Target f I → H))] = ProbabilityTheory.uniformOn Set.univ :=
  evalDist_mPi_const_uniform ($ᵗ H) SampleableType.evalDist_uniformSample

/-- The fillers of the whole frontier, from a table for one family and a table for the other. -/
@[expose] def assemble (f : Family) (I : NonemptyInterval (Fin (2 ^ h)))
    (selected : Target f I → H) (other : Target f.other I → H) : Fillers I H :=
  fun node =>
    if hf : HasFamily f node then selected ⟨node, hf⟩
    else other ⟨node, (hasFamily_other_iff f node).mpr hf⟩

/-- At a node of the selected family, the assembled fillers read the selected table. -/
@[simp] theorem assemble_selected (f : Family) (I : NonemptyInterval (Fin (2 ^ h)))
    (selected : Target f I → H) (other : Target f.other I → H) (n : Target f I) :
    assemble f I selected other n.val = selected n := by
  obtain ⟨node, hf⟩ := n
  simp [assemble, hf]

/-- At a node of the other family, the assembled fillers read the other table. -/
@[simp] theorem assemble_other (f : Family) (I : NonemptyInterval (Fin (2 ^ h)))
    (selected : Target f I → H) (other : Target f.other I → H) (n : Target f.other I) :
    assemble f I selected other n.val = other n := by
  obtain ⟨node, hf⟩ := n
  simp [assemble, (hasFamily_other_iff f node).mp hf]

/-- Assembling the two restrictions of the fillers gives the fillers back. -/
theorem assemble_restrict (f : Family) (I : NonemptyInterval (Fin (2 ^ h)))
    (fillers : Fillers I H) :
    assemble f I (fun n => fillers n.val) (fun n => fillers n.val) = fillers := by
  funext node
  simp only [assemble]
  split <;> rfl

/-- A pair of tables, one for each family, is the same as the fillers of the whole frontier. -/
@[expose] def tableEquiv (f : Family) (I : NonemptyInterval (Fin (2 ^ h))) (H : Type) :
    ((Target f I → H) × (Target f.other I → H)) ≃ Fillers I H where
  toFun tables := assemble f I tables.1 tables.2
  invFun fillers := (fun n => fillers n.val, fun n => fillers n.val)
  left_inv tables := Prod.ext (funext (assemble_selected f I tables.1 tables.2))
    (funext (assemble_other f I tables.1 tables.2))
  right_inv fillers := assemble_restrict f I fillers

/-- Drawing the two family tables independently and assembling them has the distribution of
`sampleFillers`. -/
theorem evalDist_assemble_sampleTable [SampleableType H] (f : Family)
    (I : NonemptyInterval (Fin (2 ^ h)))
    [MeasurableSpace H] [MeasurableSingletonClass H] :
    𝒟[(do
      let selected ← (sampleTable f I : ProbComp (Target f I → H))
      let other ← sampleTable f.other I
      pure (assemble f I selected other))] = 𝒟[sampleFillers I H] := by
  rw [evalDist_sampleFillers]
  simpa only [map_eq_bind_pure_comp, seq_eq_bind_map, bind_assoc, pure_bind,
    Function.comp_def] using
    evalDist_seq_map_eq_uniformOn (sampleTable f I : ProbComp (Target f I → H))
      (sampleTable f.other I) (assemble f I) (evalDist_sampleTable f I)
      (evalDist_sampleTable f.other I) Measurable.of_discrete (tableEquiv f I H).bijective

end GXMSS.Interval.Filler
