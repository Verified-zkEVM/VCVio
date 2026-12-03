/-
Copyright (c) 2024 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma, Quang Dao
-/

module
public import VCVio.OracleComp.Constructions.SampleableType.Basic
public import VCVio.OracleComp.ProbComp.Basic
public import VCVio.OracleComp.SimSemantics.SimulateQ
public import VCVio.OracleComp.EvalDist
public import VCVio.EvalDist.Monad.Map
public import VCVio.EvalDist.Prod
public import VCVio.EvalDist.Monad.Basic
public import VCVio.OracleComp.EvalDist.Measure
public import VCVio.OracleComp.EvalDist.AnswerMeasure
public import VCVio.OracleComp.Constructions.UniformFinMeasure
public import VCVio.EvalDist.Monad.UniformTable
public import ToCslib.Probability.UniformOn
public import ToMathlib.Data.FinEnum
public import Init.Data.UInt.Lemmas
public import Mathlib.Data.FinEnum
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Vector

/-!
# Patching uniform function tables

This file proves two facts about the canonical uniform sampler `$ᵗ β` of a `SampleableType`,
which is defined in `VCVio/OracleComp/Constructions/SampleableType/Basic.lean`. Its finite support
is all of `β` (`finSupport_uniformSample`). And a uniform function table `$ᵗ (D → R)` stays
uniform when some of its entries are overwritten with fresh uniform values: `patchTable l g`
overwrites the table `g` at every point of the list `l`.

## Main definitions

* `patchTable l g`: overwrite `g` at each point of `l` with a fresh draw from `$ᵗ R`.

## Main statements

* `finSupport_uniformSample`: the finite support of `$ᵗ α` is `Finset.univ`.
* `evalDist_uniformSample_patchList`: a uniform table patched at the points of any list has the
  output measure of `$ᵗ (D → R)`.
-/

@[expose] public section

universe u v w

open ENNReal MeasureTheory ProbabilityTheory

variable (α : Type) [hα : SampleableType α]

@[simp, grind =]
lemma finSupport_uniformSample [Fintype α] [DecidableEq α] :
    finSupport ($ᵗ α) = Finset.univ := by aesop

section Marginalization

/-- Overwrite the function table `g` at every point of the list `l`, with one fresh draw from
`$ᵗ R` per list entry. With `l = []` the table is returned unchanged; with `l = d :: ds` the tail
is patched first and the head point `d` is then overwritten with a fresh uniform draw.

This iterates `Function.update`, with the outermost update at the head of the list. A point that
occurs several times in `l` keeps the value drawn for its first occurrence. -/
def patchTable {D R : Type} [DecidableEq D] [SampleableType R] :
    List D → (D → R) → ProbComp (D → R)
  | [], g => pure g
  | d :: ds, g => do
      let g' ← patchTable ds g
      let u ← $ᵗ R
      pure (Function.update g' d u)

@[simp] lemma patchTable_nil {D R : Type} [DecidableEq D] [SampleableType R] (g : D → R) :
    patchTable [] g = pure g := rfl

lemma patchTable_cons {D R : Type} [DecidableEq D] [SampleableType R]
    (d : D) (ds : List D) (g : D → R) :
    patchTable (d :: ds) g =
      (do let g' ← patchTable ds g; let u ← $ᵗ R; pure (Function.update g' d u)) := rfl

/-- Drawing a uniform table and patching it at the points of a list with independent uniform
draws gives the output measure of `$ᵗ (D → R)`. Repeated points are allowed. -/
theorem evalDist_uniformSample_patchList
    {D R : Type} [Finite D] [DecidableEq D] [Finite R] [Nonempty R]
    [MeasurableSpace R] [MeasurableSingletonClass R]
    [SampleableType R] [SampleableType (D → R)] (l : List D) :
    𝒟[do let g ← $ᵗ (D → R); patchTable l g] = 𝒟[$ᵗ (D → R)] := by
  induction l with
  | nil => simp [patchTable]
  | cons d ds ih =>
      let table : ProbComp (D → R) := do let g ← $ᵗ (D → R); patchTable ds g
      have hstep :
          𝒟[do let g ← $ᵗ (D → R); patchTable (d :: ds) g] =
            𝒟[do let g ← table; let u ← $ᵗ R; pure (Function.update g d u)] := by
        simp [table, patchTable_cons, bind_assoc]
      rw [hstep, evalDist_bind_of_discrete table, ih]
      rw [← evalDist_bind_of_discrete]
      have hswap := evalDist_bind_bind_swap ($ᵗ (D → R)) ($ᵗ R)
        (fun g u => pure (Function.update g d u)) Measurable.of_discrete
      rw [hswap]
      simpa using evalDist_bind_bind_update ($ᵗ R) ($ᵗ (D → R))
        SampleableType.evalDist_uniformSample SampleableType.evalDist_uniformSample d pure

end Marginalization
