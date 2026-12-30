/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import VCVio.CryptoFoundations.GroupModel.MasterBound
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Data.List.GetD

/-!
# The decisional master theorem for discrete group models

Equally shaped symbolic tables with the same linear relations give identical exact runs.
The hidden-point runs differ by at most the sum of their two polynomial collision bounds,
jointly with the hidden point and the returned value.
-/

public section

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace GroupModel

variable {F S ι : Type}

/-- Two symbolic tables have equal lengths and the same vanishing linear combinations
in every sort. -/
@[expose] def SameKernel [CommRing F] (T₀ T₁ : Tbl (fun _ : S => MvPolynomial ι F)) : Prop :=
  ∀ s, (T₀ s).length = (T₁ s).length ∧
    ∀ r : Coeffs F, evRepr (T₀ s) r = 0 ↔ evRepr (T₁ s) r = 0

/-- Equal relation kernels identify the same pairs of representations. -/
theorem SameKernel.eq_iff [CommRing F] {T₀ T₁ : Tbl (fun _ : S => MvPolynomial ι F)}
    (h : SameKernel T₀ T₁) (s : S) (r r' : Coeffs F) :
    evRepr (T₀ s) r = evRepr (T₀ s) r' ↔ evRepr (T₁ s) r = evRepr (T₁ s) r' := by
  simpa only [map_sub, sub_eq_zero] using (h s).2 (r - r')

/-- Evaluation on a linearly independent list vanishes exactly when every in-range coefficient
is zero. -/
theorem evRepr_eq_zero_iff [CommRing F] {G : Type} [AddCommGroup G] [Module F G]
    (xs : List G) (h : LinearIndependent F xs.get) (r : Coeffs F) :
    evRepr xs r = 0 ↔ ∀ i < xs.length, r i = 0 := by
  rw [evRepr_apply, ← Fin.sum_univ_eq_sum_range]
  simp only [List.getD_eq_get]
  constructor
  · intro he i hi
    exact Fintype.linearIndependent_iff.mp h (fun j => r j) he ⟨i, hi⟩
  · intro he
    exact Finset.sum_eq_zero fun i _ => by rw [he i i.isLt, zero_smul]

/-- Equally long, linearly independent tables have the same relation kernel. -/
theorem sameKernel_of_linearIndependent [CommRing F]
    {T₀ T₁ : Tbl (fun _ : S => MvPolynomial ι F)}
    (hlen : ∀ s, (T₀ s).length = (T₁ s).length)
    (h₀ : ∀ s, LinearIndependent F (T₀ s).get)
    (h₁ : ∀ s, LinearIndependent F (T₁ s).get) : SameKernel T₀ T₁ := by
  intro s
  refine ⟨hlen s, fun r => ?_⟩
  rw [evRepr_eq_zero_iff _ (h₀ s), evRepr_eq_zero_iff _ (h₁ s), hlen s]

private theorem symbolic_discrete_eq [CommSemiring F] :
    symbolic F (discreteSig S) ι = Model.discrete (fun _ : S => MvPolynomial ι F) :=
  congrArg₂ Model.mk (funext fun o => o.elim) (funext fun o => o.elim)

/-- Evaluation of the unit representations gives back the table. -/
private theorem mapTbl_units [CommSemiring F] (T : Tbl (fun _ : S => MvPolynomial ι F))
    {n : S → ℕ} (hn : ∀ s, (T s).length = n s) :
    mapTbl (fun s => (evHom.discrete (F := F) T).toFun s)
      (fun s => List.ofFn (fun i : Fin (n s) => Pi.single (i : Handle) 1)) = T := by
  obtain rfl : (fun s => (T s).length) = n := funext hn
  funext s
  simp [mapTbl, List.map_ofFn, Function.comp_def, evRepr_single]

/-- Tables with the same shape and relation kernel give identical exact returned values.
The kernel lemma `runGen_fst_eq_of_kernel_eq` (T6) applies to the evaluation morphisms
`evHom.discrete T₀` and `evHom.discrete T₁` out of the free discrete model, on unit
representations. -/
theorem SameKernel.runGen_fst_eq [CommRing F] [DecidableEq F] [DecidableEq ι] [DecidableEq S]
    {T₀ T₁ : Tbl (fun _ : S => MvPolynomial ι F)} (h : SameKernel T₀ T₁)
    {α : Type} (oa : OracleComp (genSpec F (discreteSig S)) α) :
    Prod.fst <$> runGen (symbolic F (discreteSig S) ι) (fun _ => id) oa T₀ =
      Prod.fst <$> runGen (symbolic F (discreteSig S) ι) (fun _ => id) oa T₁ := by
  have he := runGen_fst_eq_of_kernel_eq (evHom.discrete T₀) (evHom.discrete T₁)
    (fun s r r' => by simpa only [evHom.discrete_apply] using h.eq_iff s r r') oa
    fun s => List.ofFn fun i : Fin (T₀ s).length => Pi.single (i : Handle) 1
  rwa [mapTbl_units T₀ fun _ => rfl, mapTbl_units T₁ fun s => (h s).1.symm,
    ← symbolic_discrete_eq] at he

/-- The master bound also controls the joint hidden point and returned value, after discarding
both final tables. -/
theorem measureETVDist_runGen_symbolic_fst_le [Field F] [DecidableEq F] [DecidableEq ι]
    [Fintype S] [DecidableEq S] {α : Type} [MeasurableSpace ((ι → F) × α)]
    (xs : ProbComp (ι → F)) {d q : ℕ} {ε : ℝ≥0∞}
    (hε : ∀ f : MvPolynomial ι F, f ≠ 0 → f.totalDegree ≤ d →
      Pr{let x ← xs}[MvPolynomial.eval x f = 0] ≤ ε)
    (oa : OracleComp (genSpec F (discreteSig S)) α)
    (hq : IsQueryBoundP oa (fun i => isGroupOp i = true) q)
    (tbl : Tbl (fun _ : S => MvPolynomial ι F)) (hd : DegreeLE (fun _ => d) tbl) :
    measureETVDist
      (do let x ← xs
          let z ← runGen (symbolic F (discreteSig S) ι) (fun _ p => MvPolynomial.eval x p) oa tbl
          pure (x, z.1))
      (do let x ← xs
          let z ← runGen (symbolic F (discreteSig S) ι) (fun _ => id) oa tbl
          pure (x, z.1)) ≤
      (((∑ s, (tbl s).length) + q + 1).choose 2 : ℝ≥0∞) * ε := by
  let : MeasurableSpace ((ι → F) × (α × Tbl (fun _ : S => MvPolynomial ι F))) := ⊤
  simpa only [map_bind, map_pure] using
    (measureETVDist_map_le (m := ProbComp) _ _ (fun z : (ι → F) ×
      (α × Tbl (fun _ : S => MvPolynomial ι F)) => (z.1, z.2.1)) Measurable.of_discrete).trans
      (measureETVDist_runGen_symbolic_le xs hε oa hq tbl hd)

/-! ## Decisional bounds -/

/-- The decisional master theorem (T7). Equal shapes and relation kernels bound the joint
distance of the hidden point and the output by the sum of two collision terms of
`measureETVDist_runGen_symbolic_le` (T3), one for each table. Each side uses its own degree and
root-probability bound; `q` bounds the group operations over all sorts together. -/
theorem measureETVDist_runGen_sameKernel_le [Field F] [DecidableEq F]
    [Fintype S] [DecidableEq S] {α : Type} [MeasurableSpace ((ι → F) × α)]
    (xs : ProbComp (ι → F)) {d₀ d₁ q : ℕ} {ε₀ ε₁ : ℝ≥0∞}
    (hε₀ : ∀ f : MvPolynomial ι F, f ≠ 0 → f.totalDegree ≤ d₀ →
      Pr{let x ← xs}[MvPolynomial.eval x f = 0] ≤ ε₀)
    (hε₁ : ∀ f : MvPolynomial ι F, f ≠ 0 → f.totalDegree ≤ d₁ →
      Pr{let x ← xs}[MvPolynomial.eval x f = 0] ≤ ε₁)
    (oa : OracleComp (genSpec F (discreteSig S)) α)
    (hq : IsQueryBoundP oa (fun i => isGroupOp i = true) q)
    (T₀ T₁ : Tbl (fun _ : S => MvPolynomial ι F))
    (hd₀ : DegreeLE (fun _ => d₀) T₀) (hd₁ : DegreeLE (fun _ => d₁) T₁) (h : SameKernel T₀ T₁) :
    measureETVDist
      (do let x ← xs
          let z ← runGen (symbolic F (discreteSig S) ι) (fun _ p => MvPolynomial.eval x p) oa T₀
          pure (x, z.1))
      (do let x ← xs
          let z ← runGen (symbolic F (discreteSig S) ι) (fun _ p => MvPolynomial.eval x p) oa T₁
          pure (x, z.1)) ≤
      (((∑ s, (T₀ s).length) + q + 1).choose 2 : ℝ≥0∞) * ε₀ +
      (((∑ s, (T₁ s).length) + q + 1).choose 2 : ℝ≥0∞) * ε₁ := by
  classical
  let exactRun (T : Tbl (fun _ : S => MvPolynomial ι F)) : ProbComp ((ι → F) × α) := do
    let x ← xs
    let z ← runGen (symbolic F (discreteSig S) ι) (fun _ => id) oa T
    pure (x, z.1)
  -- `SameKernel.runGen_fst_eq` identifies the exact runs, jointly with the hidden point.
  have he : exactRun T₀ = exactRun T₁ := bind_congr fun x => by
    simpa only [Functor.map_map, bind_pure_comp] using
      congrArg (Prod.mk x <$> ·) (h.runGen_fst_eq oa)
  -- Bound each side by `measureETVDist_runGen_symbolic_fst_le` and join them through the
  -- common exact run.
  have h₁ : measureETVDist _ (exactRun T₁) ≤ _ :=
    measureETVDist_runGen_symbolic_fst_le xs hε₁ oa hq T₁ hd₁
  rw [← he, measureETVDist_comm] at h₁
  exact (measureETVDist_triangle _ (exactRun T₀) _).trans
    (add_le_add (measureETVDist_runGen_symbolic_fst_le xs hε₀ oa hq T₀ hd₀) h₁)

/-- Every measurable event on the hidden point and returned value satisfies the decisional
bound in both directions. -/
theorem prEvent_runGen_sameKernel_le_add [Field F] [DecidableEq F]
    [Fintype S] [DecidableEq S] {α : Type} [MeasurableSpace ((ι → F) × α)]
    (xs : ProbComp (ι → F)) {d₀ d₁ q : ℕ} {ε₀ ε₁ : ℝ≥0∞}
    (hε₀ : ∀ f : MvPolynomial ι F, f ≠ 0 → f.totalDegree ≤ d₀ →
      Pr{let x ← xs}[MvPolynomial.eval x f = 0] ≤ ε₀)
    (hε₁ : ∀ f : MvPolynomial ι F, f ≠ 0 → f.totalDegree ≤ d₁ →
      Pr{let x ← xs}[MvPolynomial.eval x f = 0] ≤ ε₁)
    (oa : OracleComp (genSpec F (discreteSig S)) α)
    (hq : IsQueryBoundP oa (fun i => isGroupOp i = true) q)
    (T₀ T₁ : Tbl (fun _ : S => MvPolynomial ι F))
    (hd₀ : DegreeLE (fun _ => d₀) T₀) (hd₁ : DegreeLE (fun _ => d₁) T₁) (h : SameKernel T₀ T₁)
    (E : Set ((ι → F) × α)) (hE : MeasurableSet E) :
    (Pr{let x ← xs; let z ← (runGen (symbolic F (discreteSig S) ι)
        (fun _ p => MvPolynomial.eval x p) oa T₀)}[(x, z.1) ∈ E] ≤
      Pr{let x ← xs; let z ← (runGen (symbolic F (discreteSig S) ι)
        (fun _ p => MvPolynomial.eval x p) oa T₁)}[(x, z.1) ∈ E] +
      ((((∑ s, (T₀ s).length) + q + 1).choose 2 : ℝ≥0∞) * ε₀ +
      (((∑ s, (T₁ s).length) + q + 1).choose 2 : ℝ≥0∞) * ε₁)) ∧
    (Pr{let x ← xs; let z ← (runGen (symbolic F (discreteSig S) ι)
        (fun _ p => MvPolynomial.eval x p) oa T₁)}[(x, z.1) ∈ E] ≤
      Pr{let x ← xs; let z ← (runGen (symbolic F (discreteSig S) ι)
        (fun _ p => MvPolynomial.eval x p) oa T₀)}[(x, z.1) ∈ E] +
      ((((∑ s, (T₀ s).length) + q + 1).choose 2 : ℝ≥0∞) * ε₀ +
      (((∑ s, (T₁ s).length) + q + 1).choose 2 : ℝ≥0∞) * ε₁)) := by
  have hb := measureETVDist_runGen_sameKernel_le xs hε₀ hε₁ oa hq T₀ T₁ hd₀ hd₁ h
  have hl := (prEvent_le_prEvent_add_measureETVDist _ _ (· ∈ E) hE.mem).trans
    (add_le_add le_rfl hb)
  rw [measureETVDist_comm] at hb
  have hr := (prEvent_le_prEvent_add_measureETVDist _ _ (· ∈ E) hE.mem).trans
    (add_le_add le_rfl hb)
  simpa only [map_bind, bind_pure_comp, Functor.map_map] using And.intro hl hr

/-- Uniform hidden points over a finite field give the two Schwartz–Zippel terms
`choose (initial size + q + 1) 2 * (degree / card F)` in the decisional bound. -/
theorem measureETVDist_runGen_sameKernel_uniform_le [Field F] [DecidableEq F]
    [Fintype F] [SampleableType (ι → F)]
    [Fintype S] [DecidableEq S] {α : Type} [MeasurableSpace ((ι → F) × α)]
    {d₀ d₁ q : ℕ} (oa : OracleComp (genSpec F (discreteSig S)) α)
    (hq : IsQueryBoundP oa (fun i => isGroupOp i = true) q)
    (T₀ T₁ : Tbl (fun _ : S => MvPolynomial ι F))
    (hd₀ : DegreeLE (fun _ => d₀) T₀) (hd₁ : DegreeLE (fun _ => d₁) T₁) (h : SameKernel T₀ T₁) :
    measureETVDist
      (do let x ← $ᵗ (ι → F)
          let z ← runGen (symbolic F (discreteSig S) ι) (fun _ p => MvPolynomial.eval x p) oa T₀
          pure (x, z.1))
      (do let x ← $ᵗ (ι → F)
          let z ← runGen (symbolic F (discreteSig S) ι) (fun _ p => MvPolynomial.eval x p) oa T₁
          pure (x, z.1)) ≤
      (((∑ s, (T₀ s).length) + q + 1).choose 2 : ℝ≥0∞) *
        ((d₀ : ℝ≥0∞) / Fintype.card F) +
      (((∑ s, (T₁ s).length) + q + 1).choose 2 : ℝ≥0∞) *
        ((d₁ : ℝ≥0∞) / Fintype.card F) := by
  classical
  have : Finite ι := .of_injective _ (Pi.single_left_injective (one_ne_zero (α := F)))
  exact measureETVDist_runGen_sameKernel_le ($ᵗ (ι → F)) prEvent_eval_eq_zero_univ_le_div
    prEvent_eval_eq_zero_univ_le_div oa hq T₀ T₁ hd₀ hd₁ h

end GroupModel
