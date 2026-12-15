/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: VCVio Contributors
-/

module

public import VCVio.Quantum.Oracle.Model

/-!
# The quantum random-permutation model

A permutation `φ : Equiv.Perm S` of a finite additive commutative group `S` is sampled uniformly
once before the program runs, and the program may query both `φ` and `φ⁻¹` coherently in
superposition:

* the `.forward` port applies `U_φ |x, y⟩ = |x, y + φ x⟩`;
* the `.inverse` port applies `U_{φ⁻¹} |x, y⟩ = |x, y + φ⁻¹ x⟩`.

`qrpmSpec`, `permutationRuntime`, `qrpmEvalDistMap`, and `qrpmEvalDist` mirror `qromSpec` and
`additiveOracleRuntime` (`VCVio.Quantum.Oracle.Model`) and align with the conventions of
`leanEthereum/leanVM#760` (`https://github.com/leanEthereum/leanVM/pull/760`). For bitstrings with
addition modulo two, `y + φ x` is `y XOR φ x`. We also provide `swapPermSpec` for the swap-oracle
register `S × Option S` used in Carolan–Majenz (`arXiv:2609.28469`, Definition 3.1).

## References

* J. Carolan and C. Majenz, *Compressed Permutation Oracles Revisited*, arXiv:2609.28469.
* leanVM PR #760 (`kw/qrpm`), `https://github.com/leanEthereum/leanVM/pull/760`.
* Aria Naraghi, *Post-quantum soundness of leanVM* (`https://ethresear.ch/t/26382`;
  `https://github.com/aryaethn/leanvm-pq-soundness`), §7.
-/

public section

open MeasureTheory
open scoped ENNReal

universe u v w

namespace Quantum

/-- The two query directions of a two-sided permutation oracle. -/
inductive PermutationPort where
  /-- Forward evaluation `φ`. -/
  | forward
  /-- Inverse evaluation `φ⁻¹`. -/
  | inverse
  deriving DecidableEq

namespace PermutationPort

/-- Equivalence between `PermutationPort` and `Bool` (`forward ↔ true`, `inverse ↔ false`). -/
@[expose]
def equivBool : PermutationPort ≃ Bool where
  toFun
    | .forward => true
    | .inverse => false
  invFun
    | true => .forward
    | false => .inverse
  left_inv p := by cases p <;> rfl
  right_inv b := by cases b <;> rfl

instance : Fintype PermutationPort := Fintype.ofEquiv Bool equivBool.symm

end PermutationPort

section Spec

variable (S : Type) [Fintype S] [DecidableEq S]

/-- Quantum oracle specification for a two-sided permutation oracle on `S`: forward and inverse
ports, each on query/response register `S × S` with trivial classical result `Unit`. -/
@[expose, reducible]
def qrpmSpec : QuantumOracleSpec.{0, 0} where
  Port := PermutationPort
  In _ := QReg.of (S × S)
  Out _ := QReg.of (S × S)
  Result _ := Unit

/-- Quantum oracle specification for the swap-style permutation oracle on `S × Option S`
(Carolan–Majenz, arXiv:2609.28469, Definition 3.1). -/
@[expose, reducible]
def swapPermSpec : QuantumOracleSpec.{0, 0} where
  Port := PermutationPort
  In _ := QReg.of (S × Option S)
  Out _ := QReg.of (S × Option S)
  Result _ := Unit

end Spec

section Runtime

variable {S : Type} [Fintype S] [DecidableEq S] [AddCommGroup S]

/-- Runtime answering a fixed permutation `φ : Equiv.Perm S` with `U_φ` on `.forward` and
`U_{φ⁻¹}` on `.inverse`, and trivial private register `Unit`. -/
@[expose]
noncomputable def permutationRuntime (φ : Equiv.Perm S) : QuantumRuntime (qrpmSpec S) where
  D := QReg.of Unit
  init := SubState.basis ()
  step
    | .forward => (oracleQuery φ).frame Unit
    | .inverse => (oracleQuery φ.symm).frame Unit

theorem lossless_permutationRuntime_step (φ : Equiv.Perm S) (p : PermutationPort) :
    ((permutationRuntime φ).step p).Lossless := by
  cases p
  exacts [(lossless_oracleQuery φ).frame Unit, (lossless_oracleQuery φ.symm).frame Unit]

theorem trace_re_permutationRuntime_init (φ : Equiv.Perm S) :
    (permutationRuntime φ).init.matrix.trace.re = 1 :=
  (congrArg Complex.re (SubState.trace_basis (A := Unit) ())).trans Complex.one_re

variable {L : LocalSig.{u, v}} {W : QReg → Type w} {A B : QReg} {α β : Type*}

/-- Observed outcome distribution in the quantum random-permutation model when `φ` is drawn
uniformly from `Equiv.Perm S` and observed via `f φ leaf`. -/
@[expose]
noncomputable def qrpmEvalDistMap [MeasurableSpace β] (I : L.Interp)
    (x : QuantumComp L (qrpmSpec S) W A) (ρ : SubState A)
    (f : Equiv.Perm S → (Σ u, W u) → β) : Measure β :=
  sampledEvalDistMap permutationRuntime I x ρ f

/-- Leaf outcome distribution in the quantum random-permutation model. -/
@[expose]
noncomputable def qrpmEvalDist [MeasurableSpace (Σ u, W u)] (I : L.Interp)
    (x : QuantumComp L (qrpmSpec S) W A) (ρ : SubState A) : Measure (Σ u, W u) :=
  sampledEvalDist permutationRuntime I x ρ

/-- Fixed-final-register observed outcome distribution in the QRPM. -/
@[expose]
noncomputable def qrpmEvalDistMap₂ [MeasurableSpace β] (I : L.Interp)
    (x : QuantumComp₂ L (qrpmSpec S) A B α) (ρ : SubState A)
    (f : Equiv.Perm S → α → β) : Measure β :=
  sampledEvalDistMap₂ permutationRuntime I x ρ f

/-- Fixed-final-register value distribution in the QRPM. -/
@[expose]
noncomputable def qrpmEvalDist₂ [MeasurableSpace α] (I : L.Interp)
    (x : QuantumComp₂ L (qrpmSpec S) A B α) (ρ : SubState A) : Measure α :=
  sampledEvalDist₂ permutationRuntime I x ρ

/-- Observing the leaf recovers `qrpmEvalDist`. -/
theorem qrpmEvalDistMap_id [MeasurableSpace (Σ u, W u)] (I : L.Interp)
    (x : QuantumComp L (qrpmSpec S) W A) (ρ : SubState A) :
    qrpmEvalDistMap I x ρ (fun _ p ↦ p) = qrpmEvalDist I x ρ :=
  sampledEvalDistMap_id _ I x ρ

/-- The QRPM leaf distribution is the uniform average over all `|S|!` permutations. -/
theorem qrpmEvalDist_eq_sum [MeasurableSpace (Σ u, W u)] (I : L.Interp)
    (x : QuantumComp L (qrpmSpec S) W A) (ρ : SubState A) :
    qrpmEvalDist I x ρ =
      ((Fintype.card S).factorial : ℝ≥0∞)⁻¹ •
        ∑ φ : Equiv.Perm S, (permutationRuntime φ).evalDist I x ρ := by
  rw [qrpmEvalDist, sampledEvalDist_eq_sum, Fintype.card_perm]

/-- A lossless program's QRPM leaf distribution has total mass `tr ρ`. -/
theorem qrpmEvalDist_apply_univ_of_lossless [MeasurableSpace (Σ u, W u)] {I : L.Interp}
    {x : QuantumComp L (qrpmSpec S) W A} (hx : x.Lossless I) (ρ : SubState A) :
    qrpmEvalDist I x ρ Set.univ = ENNReal.ofReal ρ.matrix.trace.re := by
  rw [qrpmEvalDist, sampledEvalDist_apply_univ
    (fun φ ↦ (permutationRuntime φ).lossless_run I hx (lossless_permutationRuntime_step φ))
    trace_re_permutationRuntime_init, mul_one]

/-- A lossless program from a trace-one initial state induces a probability measure in QRPM. -/
theorem isProbabilityMeasure_qrpmEvalDist [MeasurableSpace (Σ u, W u)] {I : L.Interp}
    {x : QuantumComp L (qrpmSpec S) W A} (hx : x.Lossless I) {ρ : SubState A}
    (hρ : ρ.matrix.trace = 1) : IsProbabilityMeasure (qrpmEvalDist I x ρ) :=
  ⟨by rw [qrpmEvalDist_apply_univ_of_lossless hx, hρ, Complex.one_re, ENNReal.ofReal_one]⟩

/-- A zero-query program runs identically against every permutation. -/
theorem run_permutationRuntime_eq_of_isQueryBound_zero (I : L.Interp)
    {x : QuantumComp L (qrpmSpec S) W A} (hx : x.IsQueryBound 0) (φ ψ : Equiv.Perm S) :
    (permutationRuntime φ).run I x = (permutationRuntime ψ).run I x :=
  QuantumRuntime.run_congr_of_isQueryBound I hx fun _ h ↦ absurd rfl h

omit [AddCommGroup S] in
private theorem sum_tsum_guess_perm {ι : Type*} (w : ι → ℝ≥0∞) (x y : ι → S) :
    ∑ φ : Equiv.Perm S, (Fintype.card (Equiv.Perm S) : ℝ≥0∞)⁻¹ *
        ∑' i, w i * Set.indicator {True} 1 (y i = φ (x i)) =
      (∑' i, w i) / Fintype.card S := by
  classical
  have hcount : ∀ i, ∑ φ : Equiv.Perm S, (Fintype.card (Equiv.Perm S) : ℝ≥0∞)⁻¹ *
      (if y i = φ (x i) then 1 else 0) = (Fintype.card S : ℝ≥0∞)⁻¹ := fun i ↦ by
    have hfib : ∀ z : S, (Finset.univ.filter fun φ : Equiv.Perm S ↦ φ (x i) = z).card =
        (Finset.univ.filter fun φ : Equiv.Perm S ↦ φ (x i) = y i).card := by
      intro z
      refine Finset.card_bij (fun φ _ ↦ φ.trans (Equiv.swap (y i) z)) ?_ ?_ ?_
      · intro φ hφ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hφ ⊢
        dsimp only [Equiv.coe_trans, Function.comp_apply]
        rw [hφ, Equiv.swap_apply_right]
      · intro φ₁ _ φ₂ _ h
        ext s
        have hs := congrArg (fun p : Equiv.Perm S ↦ (Equiv.swap (y i) z) (p s)) h
        simpa [Equiv.trans_apply] using hs
      · intro φ hφ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hφ
        refine ⟨φ.trans (Equiv.swap (y i) z), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          dsimp only [Equiv.coe_trans, Function.comp_apply]
          rw [hφ, Equiv.swap_apply_left]
        · ext s
          simp [Equiv.trans_apply]
    have hc : (Finset.univ.filter fun φ : Equiv.Perm S ↦ φ (x i) = y i).card * Fintype.card S =
        Fintype.card (Equiv.Perm S) := by
      have htot := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Equiv.Perm S)))
        (t := (Finset.univ : Finset S)) (f := fun φ ↦ φ (x i)) fun _ _ ↦ Finset.mem_univ _
      rw [Finset.card_univ] at htot
      rw [htot, Finset.sum_congr rfl fun z _ ↦ hfib z, Finset.sum_const, Finset.card_univ,
        smul_eq_mul, mul_comm]
    have hfilter : (Finset.univ.filter fun φ : Equiv.Perm S ↦ y i = φ (x i)) =
        Finset.univ.filter fun φ : Equiv.Perm S ↦ φ (x i) = y i :=
      Finset.filter_congr fun _ _ ↦ eq_comm
    have hne : ((Finset.univ.filter fun φ : Equiv.Perm S ↦ φ (x i) = y i).card : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr fun h0 ↦
        (Fintype.card_pos (α := Equiv.Perm S)).ne' (by rw [← hc, h0, zero_mul])
    rw [← Finset.mul_sum, Finset.sum_boole, hfilter, ← hc, Nat.cast_mul,
      ENNReal.mul_inv (Or.inl hne) (Or.inl (ENNReal.natCast_ne_top _)), mul_right_comm,
      ENNReal.inv_mul_cancel hne (ENNReal.natCast_ne_top _), one_mul]
  have hterm : ∀ i, ∑ φ : Equiv.Perm S, (Fintype.card (Equiv.Perm S) : ℝ≥0∞)⁻¹ *
      (w i * Set.indicator {True} 1 (y i = φ (x i))) = w i * (Fintype.card S : ℝ≥0∞)⁻¹ :=
    fun i ↦ by
      rw [← hcount i, Finset.mul_sum]
      refine Finset.sum_congr rfl fun φ _ ↦ ?_
      rw [mul_left_comm]
      congr 2
      by_cases h : y i = φ (x i) <;> simp [h]
  simp only [← ENNReal.tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
  simp only [hterm]
  rw [ENNReal.tsum_mul_right, div_eq_mul_inv]

/-- A zero-query lossless program guesses `φ (gx p) = gy p` with probability `1 / |S|`. -/
theorem qrpmEvalDistMap_guess_zero_of_trace_eq_one (I : L.Interp)
    {x : QuantumComp L (qrpmSpec S) W A} (hx : x.IsQueryBound 0) (hl : x.Lossless I)
    (gx gy : (Σ u, W u) → S) {ρ : SubState A} (hρ : ρ.matrix.trace = 1) :
    qrpmEvalDistMap I x ρ (fun φ p ↦ gy p = φ (gx p)) {True} = (Fintype.card S : ℝ≥0∞)⁻¹ := by
  have hw : ∀ (φ : Equiv.Perm S) (p : Σ u, W u),
      (permutationRuntime φ).jointPost I x ρ p =
        (permutationRuntime (Equiv.refl S)).jointPost I x ρ p := fun φ p ↦ by
    unfold QuantumRuntime.jointPost
    rw [run_permutationRuntime_eq_of_isQueryBound_zero I hx φ (Equiv.refl S)]
    rfl
  rw [qrpmEvalDistMap, sampledEvalDistMap_apply _ _ _ _ _ (MeasurableSet.singleton True)]
  simp only [QuantumRuntime.evalDistMap_apply _ _ _ _ _ (MeasurableSet.singleton True)]
  have hloss : ENNReal.ofReal
      (MatrixMap.familyTrace ((permutationRuntime (Equiv.refl S)).run I x).branch
        (ρ.prod (permutationRuntime (Equiv.refl S)).init).matrix).re = 1 := by
    have htr := (permutationRuntime (Equiv.refl S)).lossless_run I hl
      (lossless_permutationRuntime_step (Equiv.refl S))
    rw [htr (ρ.prod (permutationRuntime (Equiv.refl S)).init).matrix, SubState.trace_re_prod,
      trace_re_permutationRuntime_init, mul_one, hρ, Complex.one_re, ENNReal.ofReal_one]
  refine (Finset.sum_congr rfl fun φ _ ↦
    congrArg _ (tsum_congr fun p ↦ by rw [hw φ p])).trans ?_
  refine (sum_tsum_guess_perm (fun p ↦ ENNReal.ofReal
    ((permutationRuntime (Equiv.refl S)).jointPost I x ρ p).matrix.trace.re) gx gy).trans ?_
  rw [(permutationRuntime (Equiv.refl S)).tsum_jointPost_trace I x ρ, hloss]
  simp

end Runtime

end Quantum
