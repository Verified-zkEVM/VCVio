/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# Resampling a slice of a uniform table

An embedding splits the input domain into its image and complement. Drawing fresh values on
that image reproduces the joint law of a uniform table and its restriction to the image.
The comparison retains full responses and applies to any observation of the slice and table.
-/

public section

namespace OracleComp

variable {D I R : Type}

/-- A table splits into its values on the embedded addresses and on their complement. -/
noncomputable def tableSliceEquiv (address : I ↪ D) :
    (D → R) ≃ (I → R) × ({x : D // x ∉ Set.range address} → R) := by
  classical
  let domain := (Equiv.sumCongr (Equiv.ofInjective address address.injective)
    (Equiv.refl _)).trans (Equiv.sumCompl (· ∈ Set.range address))
  exact (Equiv.piCongrLeft' (fun _ => R) domain.symm).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

@[simp]
theorem tableSliceEquiv_fst (address : I ↪ D) (table : D → R) (i : I) :
    (tableSliceEquiv address table).1 i = table (address i) := by
  classical
  rfl

@[simp]
theorem tableSliceEquiv_snd (address : I ↪ D) (table : D → R)
    (x : {x : D // x ∉ Set.range address}) :
    (tableSliceEquiv address table).2 x = table x := by
  classical
  rfl

/-- Replace the values on the embedded addresses, leaving the rest of the table unchanged. -/
noncomputable def replaceTableSlice (address : I ↪ D)
    (tape : I → R) (table : D → R) : D → R :=
  (tableSliceEquiv address).symm (tape, (tableSliceEquiv address table).2)

@[simp]
theorem replaceTableSlice_apply (address : I ↪ D) (tape : I → R) (table : D → R) (i : I) :
    replaceTableSlice address tape table (address i) = tape i := by
  rw [← tableSliceEquiv_fst address (replaceTableSlice address tape table) i]
  simp only [replaceTableSlice, Equiv.apply_symm_apply]

theorem replaceTableSlice_of_not_mem (address : I ↪ D) (tape : I → R) (table : D → R)
    {x : D} (hx : x ∉ Set.range address) :
    replaceTableSlice address tape table x = table x := by
  rw [← tableSliceEquiv_snd address (replaceTableSlice address tape table) ⟨x, hx⟩]
  simp only [replaceTableSlice, Equiv.apply_symm_apply, tableSliceEquiv_snd]

/-- A fresh independent slice and a uniform base table reproduce a uniform table jointly
with its restriction to the embedded addresses. -/
theorem evalDist_replaceTableSlice {α : Type} (address : I ↪ D)
    [Fintype D] [Fintype I] [SampleableType R]
    [MeasurableSpace α] (observe : (I → R) → (D → R) → ProbComp α) :
    𝒟[do let tape ← $ᵗ (I → R); let table ← $ᵗ (D → R)
          observe tape (replaceTableSlice address tape table)] =
      𝒟[do let table ← $ᵗ (D → R); observe (fun i => table (address i)) table] := by
  let : Fintype {x : D // x ∉ Set.range address} := Fintype.ofFinite _
  have restrict (table : D → R) : (tableSliceEquiv address table).1 =
      fun i => table (address i) := funext (tableSliceEquiv_fst address table)
  simpa only [replaceTableSlice, restrict] using
    SampleableType.evalDist_uniformSample_bind_equiv_symm (tableSliceEquiv address) observe

end OracleComp
