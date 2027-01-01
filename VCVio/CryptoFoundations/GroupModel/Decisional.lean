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

A difference between the kernels is an attack under one more hypothesis. Suppose that a
representation `r` evaluates to zero on one table and to a polynomial `W` on the other. The
generic computation `reprZeroTest` builds the entry that `r` describes and tests it against zero.
Its advantage is at least `1 - ε` for every bound `ε` on the probability that `W` vanishes at
the hidden point (`sub_le_prEvent_runGen_reprZeroTest_sub`). For uniform points and a nonzero `W`
of total degree at most `d` it is at least `1 - d / |F|`, which is vacuous when `|F| ≤ d`. Over
a field with at least `2 ^ 254` elements and for `W` of total degree at most `2 ^ 32` it is at
least `1 - 2 ^ (-222)`. Every handle the computation scales reads a given entry when `r i = 0` for
`N ≤ i` and each table holds at least `N` entries in sort `s`.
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

/-! ## The attack half -/

/-- Add `r i • i`, the entry of handle `i` scaled by `r i`, to the entry of handle `acc` in sort
`s` for each handle `i < n` with `r i ≠ 0`, and return the handle of the sum. A generic
computation at `discreteSig S`. Each nonzero coefficient costs one `smul` and one `add` query,
and zero coefficients cost nothing. Every query appends to the table of `s`, so the handle `i`
reads the given entry `i` only if that table held more than `i` entries before the first
append. -/
@[expose] def addRepr [Zero F] [DecidableEq F] (s : S) (r : Coeffs F) :
    ℕ → Handle → OracleComp (genSpec F (discreteSig S)) Handle
  | 0, acc => pure acc
  | n + 1, acc => do
      let a ← addRepr s r n acc
      if r n = 0 then pure a else do
        let t ← OracleComp.lift ((genSpec F (discreteSig S)).query (.inl (.smul s (r n) n)))
        OracleComp.lift ((genSpec F (discreteSig S)).query (.inl (.add s a t)))

/-- The distinguisher of the attack half, a generic computation at `discreteSig S`. In sort `s`
it appends a zero entry `z` with `smul s 0 0`, adds `∑ i < N, r i • i` to `z` with `addRepr`,
and returns the answer of the equality test between the sum and `z`. -/
@[expose] def reprZeroTest [Zero F] [DecidableEq F] (s : S) (r : Coeffs F) (N : ℕ) :
    OracleComp (genSpec F (discreteSig S)) Bool := do
  let z ← OracleComp.lift ((genSpec F (discreteSig S)).query (.inl (.smul s 0 0)))
  let a ← addRepr s r N z
  OracleComp.lift ((genSpec F (discreteSig S)).query (.inl (.eq s a z)))

/-- A run of `addRepr s r n acc` adds `∑ i < n, r i • i` to the entry `acc`, when `acc` and every
handle below `n` are in range of the table it starts from. -/
private theorem runGen_addRepr [CommSemiring F] [DecidableEq F] [DecidableEq S] {V U : S → Type}
    [∀ s, AddCommMonoid (V s)] [∀ s, Module F (V s)] [∀ s, DecidableEq (U s)]
    (M : Model F (discreteSig S) V) (obs : (s : S) → V s → U s) (s : S) (r : Coeffs F)
    (acc : Handle) (tbl : Tbl V) (hacc : acc < (tbl s).length) (n : ℕ)
    (hn : n ≤ (tbl s).length) :
    ∃ a tbl', runGen M obs (addRepr s r n acc) tbl = pure (a, tbl') ∧ tbl s <+: tbl' s ∧
      a < (tbl' s).length ∧
      lookup tbl' s a = lookup tbl s acc + ∑ i ∈ Finset.range n, r i • lookup tbl s i := by
  induction n with
  | zero => exact ⟨acc, tbl, rfl, List.prefix_refl _, hacc, by simp⟩
  | succ n ih =>
    obtain ⟨a, tbl₁, hrun, hp, ha, hv⟩ := ih (Nat.le_of_succ_le hn)
    have hn₁ : lookup tbl₁ s n = lookup tbl s n := lookup_eq_of_prefix s hp n hn
    by_cases hr : r n = 0
    · refine ⟨a, tbl₁, ?_, hp, ha, ?_⟩
      · simp only [addRepr, runGen_bind, hrun, pure_bind, hr, ↓reduceIte, runGen_pure]
      · rw [hv, Finset.sum_range_succ, hr, zero_smul, add_zero]
    · have h₂ := lookup_append_old tbl₁ s (r n • lookup tbl₁ s n) s a ha
      have h₃ := lookup_append_fresh tbl₁ s (r n • lookup tbl₁ s n)
      have hp₂ := extends_append tbl₁ s (r n • lookup tbl₁ s n) s
      refine ⟨(append tbl₁ s (r n • lookup tbl₁ s n) s).length,
        append (append tbl₁ s (r n • lookup tbl₁ s n)) s
        (lookup (append tbl₁ s (r n • lookup tbl₁ s n)) s a +
          lookup (append tbl₁ s (r n • lookup tbl₁ s n)) s (tbl₁ s).length), ?_,
        hp.trans (hp₂.trans (extends_append _ s _ s)), by simp [append], ?_⟩
      · simp only [addRepr, runGen_bind, hrun, pure_bind, hr, ↓reduceIte]
        erw [runGen_smul, pure_bind, runGen_add]
      · rw [lookup_append_fresh, h₂, h₃, hv, hn₁, Finset.sum_range_succ, add_assoc]

/-- On every model and observation at `discreteSig S`, `reprZeroTest s r N` returns whether the
entry `evRepr (tbl s) r` that `r` describes has the observation of zero. The hypotheses make every
handle `i < N` that the program scales read the given entry `i`: `r i = 0` for `N ≤ i`, and the
table of `s` holds at least `N` entries. -/
theorem fst_map_runGen_reprZeroTest [CommSemiring F] [DecidableEq F] [DecidableEq S]
    {V U : S → Type} [∀ s, AddCommMonoid (V s)] [∀ s, Module F (V s)] [∀ s, DecidableEq (U s)]
    (M : Model F (discreteSig S) V) (obs : (s : S) → V s → U s) (s : S) (r : Coeffs F) {N : ℕ}
    (hr : ∀ i, N ≤ i → r i = 0) (tbl : Tbl V) (hN : N ≤ (tbl s).length) :
    Prod.fst <$> runGen M obs (reprZeroTest s r N) tbl =
      pure (decide (obs s (evRepr (tbl s) r) = obs s 0)) := by
  have hp₁ := extends_append tbl s ((0 : F) • lookup tbl s 0) s
  have hz : (tbl s).length < (append tbl s ((0 : F) • lookup tbl s 0) s).length := by
    simp [append]
  obtain ⟨a, tbl', hrun, hp, -, hv⟩ :=
    runGen_addRepr M obs s r _ _ hz N (hN.trans hp₁.length_le)
  have hz' : lookup tbl' s (tbl s).length = 0 := by
    rw [lookup_eq_of_prefix s hp _ hz, lookup_append_fresh, zero_smul]
  have hsum : lookup tbl' s a = evRepr (tbl s) r := by
    rw [hv, lookup_append_fresh, zero_smul, zero_add, evRepr_apply]
    refine (Finset.sum_congr rfl fun i hi => ?_).trans
      (Finset.sum_subset (fun i hi => Finset.mem_range.mpr
        ((Finset.mem_range.mp hi).trans_le hN)) fun i _ hi => ?_)
    · exact congrArg (r i • ·)
        (lookup_append_old _ _ _ _ _ ((Finset.mem_range.mp hi).trans_le hN))
    · rw [hr i (by simpa using hi), zero_smul]
  have heq : runGen M obs
      (OracleComp.lift ((genSpec F (discreteSig S)).query (.inl (.eq s a (tbl s).length)))) tbl' =
      pure (decide (obs s (lookup tbl' s a) = obs s (lookup tbl' s (tbl s).length)), tbl') := rfl
  unfold reprZeroTest
  erw [runGen_bind, runGen_smul, pure_bind, runGen_bind, hrun, pure_bind, heq, map_pure, hsum, hz']

/-- On symbolic tables, with the hidden point `x ← xs`, `reprZeroTest s r N` returns `true` with
the probability that the polynomial `evRepr (T s) r` vanishes at `x`. In particular it returns
`true` with probability one when `evRepr (T s) r = 0`. The hypotheses are those of
`fst_map_runGen_reprZeroTest`: `r i = 0` for `N ≤ i`, and `T s` has at least `N` entries. -/
theorem prEvent_runGen_reprZeroTest_eq [CommSemiring F] [DecidableEq F] [DecidableEq S]
    (xs : ProbComp (ι → F)) (s : S) (r : Coeffs F) {N : ℕ} (hr : ∀ i, N ≤ i → r i = 0)
    (T : Tbl (fun _ : S => MvPolynomial ι F)) (hN : N ≤ (T s).length) :
    Pr{let x ← xs; let z ← (runGen (symbolic F (discreteSig S) ι)
        (fun _ p => MvPolynomial.eval x p) (reprZeroTest s r N) T)}[z.1 = true] =
      Pr{let x ← xs}[MvPolynomial.eval x (evRepr (T s) r) = 0] := by
  refine (prEvent_bind_congr_of_forall xs
    (fun x => runGen (symbolic F (discreteSig S) ι) (fun _ p => MvPolynomial.eval x p)
      (reprZeroTest s r N) T)
    (fun _ => (pure () : ProbComp Unit)) (fun _ z => z.1 = true)
    (fun x _ => MvPolynomial.eval x (evRepr (T s) r) = 0) fun x => ?_).trans (by simp)
  have h := fst_map_runGen_reprZeroTest (symbolic F (discreteSig S) ι)
    (fun _ p => MvPolynomial.eval x p) s r hr T hN
  simp only [map_zero] at h
  refine (prEvent_map (runGen (symbolic F (discreteSig S) ι) (fun _ p => MvPolynomial.eval x p)
    (reprZeroTest s r N) T) Prod.fst (fun b => b = true)).symm.trans ?_
  rw [h]
  simp

/-- The attack half of the decisional master theorem (T7), at `discreteSig S` (no structure
maps). The distinguisher is the generic computation `reprZeroTest s r N`, and the problem is
generic: tell the symbolic table `T₀` from `T₁` at a hidden point `x ← xs`. Suppose that `r`
evaluates to zero on `T₀` and that the polynomial `W = evRepr (T₁ s) r` vanishes at `x` with
probability at most `ε`. Then the advantage of the distinguisher is at least `1 - ε`.

A root bound as in `measureETVDist_runGen_sameKernel_le` gives `ε` for every nonzero `W` of
total degree at most `d`, and at `d = deg W` this is the bound `1 − ε (deg W)` of the attack
half. The distinguisher receives `r` and does not find it. It makes at most `2 * k + 1` group
operations, where `k` counts the nonzero `r i` with `i < N` (`isQueryBoundP_reprZeroTest`). The
hypotheses `hr` (`r i = 0` for `N ≤ i`), `hN₀` and `hN₁` (both tables hold at least `N` entries in
sort `s`) make every handle it scales read a given entry. The bound is vacuous when `1 ≤ ε`. -/
theorem sub_le_prEvent_runGen_reprZeroTest_sub [CommSemiring F] [DecidableEq F] [DecidableEq S]
    (xs : ProbComp (ι → F)) (s : S) (r : Coeffs F) {N : ℕ} {ε : ℝ≥0∞}
    (hr : ∀ i, N ≤ i → r i = 0) (T₀ T₁ : Tbl (fun _ : S => MvPolynomial ι F))
    (hN₀ : N ≤ (T₀ s).length) (hN₁ : N ≤ (T₁ s).length) (h₀ : evRepr (T₀ s) r = 0)
    (hε : Pr{let x ← xs}[MvPolynomial.eval x (evRepr (T₁ s) r) = 0] ≤ ε) :
    1 - ε ≤
      Pr{let x ← xs; let z ← (runGen (symbolic F (discreteSig S) ι)
        (fun _ p => MvPolynomial.eval x p) (reprZeroTest s r N) T₀)}[z.1 = true] -
      Pr{let x ← xs; let z ← (runGen (symbolic F (discreteSig S) ι)
        (fun _ p => MvPolynomial.eval x p) (reprZeroTest s r N) T₁)}[z.1 = true] := by
  have h₁ : Pr{let x ← xs}[MvPolynomial.eval x (0 : MvPolynomial ι F) = 0] = 1 := by simp
  rw [prEvent_runGen_reprZeroTest_eq xs s r hr T₀ hN₀,
    prEvent_runGen_reprZeroTest_eq xs s r hr T₁ hN₁, h₀, h₁]
  exact tsub_le_tsub_left hε 1

/-- The attack half for uniform hidden points over a finite integral domain, at `discreteSig S`
(no structure maps). The distinguisher is the generic computation `reprZeroTest s r N`, and the
problem is generic. If `r` evaluates to zero on `T₀` and to a nonzero polynomial of total degree
at most `d` on `T₁`, then its advantage is at least `1 - d / |F|` (Schwartz–Zippel,
`prEvent_eval_eq_zero_univ_le_div`). The hypotheses `hr` (`r i = 0` for `N ≤ i`), `hN₀` and `hN₁`
(both tables hold at least `N` entries in sort `s`) are those of
`sub_le_prEvent_runGen_reprZeroTest_sub`. The bound is vacuous when `|F| ≤ d`. Over a field with
`p` elements, `X ^ p - X` is nonzero, of total degree `p`, and vanishes at every point, and there
the bound is `0`. -/
theorem sub_div_le_prEvent_runGen_reprZeroTest_sub_uniform [CommRing F] [IsDomain F]
    [DecidableEq F] [Fintype F] [SampleableType (ι → F)] [DecidableEq S]
    (s : S) (r : Coeffs F) {N d : ℕ} (hr : ∀ i, N ≤ i → r i = 0)
    (T₀ T₁ : Tbl (fun _ : S => MvPolynomial ι F))
    (hN₀ : N ≤ (T₀ s).length) (hN₁ : N ≤ (T₁ s).length) (h₀ : evRepr (T₀ s) r = 0)
    (hW : evRepr (T₁ s) r ≠ 0) (hd : (evRepr (T₁ s) r).totalDegree ≤ d) :
    1 - (d : ℝ≥0∞) / Fintype.card F ≤
      Pr{let x ← $ᵗ (ι → F); let z ← (runGen (symbolic F (discreteSig S) ι)
        (fun _ p => MvPolynomial.eval x p) (reprZeroTest s r N) T₀)}[z.1 = true] -
      Pr{let x ← $ᵗ (ι → F); let z ← (runGen (symbolic F (discreteSig S) ι)
        (fun _ p => MvPolynomial.eval x p) (reprZeroTest s r N) T₁)}[z.1 = true] := by
  classical
  have : Finite ι := .of_injective _ (Pi.single_left_injective (one_ne_zero (α := F)))
  exact sub_le_prEvent_runGen_reprZeroTest_sub _ s r hr T₀ T₁ hN₀ hN₁ h₀
    (prEvent_eval_eq_zero_univ_le_div _ hW hd)

/-- `addRepr s r n acc` makes two group operations for each nonzero `r i` with `i < n`. -/
private theorem isQueryBoundP_addRepr [Zero F] [DecidableEq F] (s : S) (r : Coeffs F)
    (n : ℕ) (acc : Handle) :
    IsQueryBoundP (addRepr s r n acc) (fun i => isGroupOp i = true)
      (∑ i ∈ Finset.range n, if r i = 0 then 0 else 2) := by
  induction n with
  | zero => simp [addRepr]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    by_cases hr : r n = 0
    · exact isQueryBoundP_bind_le (m := 0) ih (fun a _ => by simp [hr]) (by simp [hr])
    · refine isQueryBoundP_bind_le (m := 2) ih (fun a _ => ?_) (by simp [hr])
      simp only [hr, ↓reduceIte, OracleComp.lift]
      erw [isQueryBoundP_query_bind_iff]
      refine ⟨by simp [isGroupOp], fun t => ?_⟩
      erw [isQueryBoundP_query_iff]
      simp [isGroupOp]

/-- On every path `reprZeroTest s r N` makes at most `2 * k + 1` group operations, where `k`
counts the nonzero `r i` with `i < N`: one `smul` for the zero entry, and one `smul` and one
`add` for each nonzero coefficient. These are all the group operations it queries, and its
equality test is free. The zero entry is a fresh handle, so the test does not depend on which
handles are out of range. -/
theorem isQueryBoundP_reprZeroTest [Zero F] [DecidableEq F] (s : S) (r : Coeffs F) (N : ℕ) :
    IsQueryBoundP (reprZeroTest s r N) (fun i => isGroupOp i = true)
      (2 * {i ∈ Finset.range N | r i ≠ 0}.card + 1) := by
  have hk : (∑ i ∈ Finset.range N, if r i = 0 then 0 else 2) + 0 =
      2 * {i ∈ Finset.range N | r i ≠ 0}.card := by
    rw [add_zero, Finset.card_filter, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by by_cases h : r i = 0 <;> simp [h]
  rw [add_comm]
  refine isQueryBoundP_bind_le (n := 1) ?_ (fun z _ => isQueryBoundP_bind_le
    (isQueryBoundP_addRepr s r N z) (fun a _ => ?_) hk.le) le_rfl
  · erw [isQueryBoundP_query_iff]
    simp [isGroupOp]
  · erw [isQueryBoundP_query_iff]
    simp [isGroupOp]
    rfl

end GroupModel
