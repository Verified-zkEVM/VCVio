/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import VCVio.Quantum.Oracle.Parallel
public import QuantumFoundations.MatrixMap.Comparison
public import QuantumFoundations.MatrixMap.Conjugation
import VCVio.Quantum.Foundations.TraceComparison

/-!
# Reprogramming one parallel oracle round

The difference of two parallel additive oracles is supported on the union of query slots
whose inputs belong to the disagreement set. Its squared Kraus weight is at most four times
the input weight on this union. Repeated inputs require no distinctness assumption.

A common completely positive trace-nonincreasing finishing map may follow either oracle.
It can depend on fixed classical challenge data, and the input may include an arbitrary
spectator register. Thus conditioning on hidden points retains their correlation with the
final verification event; an adversary-only marginal comparison is unnecessary.

## References

* C. Zalka, Grover's quantum searching algorithm is optimal, arXiv:quant-ph/9711070v2,
  §4, equations 23–26.
* Afshar et al., On the (Im)possibility of Time-Lock Puzzles in the Quantum Random Oracle
  Model, §5, Lemma 5.4.
-/

public section

open Matrix
open scoped ENNReal ComplexOrder Kronecker

namespace Quantum

private theorem sub_kronecker_eq {A B C D : Type*} (U V : Matrix A B ℂ)
    (W : Matrix C D ℂ) :
    (U - V) ⊗ₖ W = U ⊗ₖ W - V ⊗ₖ W := by
  ext
  simp [sub_mul]

open Classical in
private theorem sum_union_incidence_le {X : Type} {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (S : Ω → Set X) (δ : ℝ)
    (hS : ∀ x, ∑ ω, (if x ∈ S ω then w ω else 0) ≤ δ)
    (k : ℕ) (z : Fin k → X) :
    ∑ ω, (if ∃ i, z i ∈ S ω then w ω else 0) ≤ k * δ := by
  calc
    _ ≤ ∑ ω, ∑ i : Fin k, if z i ∈ S ω then w ω else 0 := by
      refine Finset.sum_le_sum fun ω _ ↦ ?_
      have hn (i : Fin k) : 0 ≤ if z i ∈ S ω then w ω else 0 := by
        have := hw ω
        positivity
      split_ifs with hh
      · obtain ⟨i, hi⟩ := hh
        exact (ite_eq_left hi).ge.trans
          (Finset.single_le_sum (fun j _ ↦ hn j) (Finset.mem_univ i))
      · exact Finset.sum_nonneg fun i _ ↦ hn i
    _ = ∑ i : Fin k, ∑ ω, if z i ∈ S ω then w ω else 0 := Finset.sum_comm
    _ ≤ ∑ _i : Fin k, δ := Finset.sum_le_sum fun i _ ↦ hS (z i)
    _ = k * δ := by simp

section projectors

variable {X Y : Type} [DecidableEq X] [DecidableEq Y]

open Classical in
/-- The basis projector onto tuples with at least one query input in `S`. -/
@[expose]
noncomputable def parallelInputProjector (k : ℕ) (S : Set X) :
    Matrix (Fin k → X × Y) (Fin k → X × Y) ℂ :=
  Matrix.diagonal fun z ↦ if ∃ i, (z i).1 ∈ S then 1 else 0

/-- The query-union projector is Hermitian. -/
theorem parallelInputProjector_conjTranspose (k : ℕ) (S : Set X) :
    (parallelInputProjector (Y := Y) k S)ᴴ = parallelInputProjector k S := by
  simp [parallelInputProjector, diagonal_conjTranspose, apply_ite]

variable [Fintype X] [Fintype Y]

/-- Projecting onto the query union twice is the same as projecting once. -/
theorem parallelInputProjector_mul_self (k : ℕ) (S : Set X) :
    parallelInputProjector (Y := Y) k S * parallelInputProjector k S =
      parallelInputProjector k S := by
  simp [parallelInputProjector]

open Classical in
/-- The weight of the query union is the sum of the selected diagonal weights. -/
theorem re_trace_conj_parallelInputProjector (k : ℕ) (S : Set X)
    (ρ : Matrix (Fin k → X × Y) (Fin k → X × Y) ℂ) :
    (MatrixMap.conj (parallelInputProjector (Y := Y) k S) ρ).trace.re =
      ∑ z, if ∃ i, (z i).1 ∈ S then (ρ z z).re else 0 := by
  rw [MatrixMap.conj_apply, parallelInputProjector_conjTranspose]
  simp only [parallelInputProjector, Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  split_ifs <;> simp_all

/-- Summing the query-union weights over all possible single hidden inputs costs at most
one input trace per slot, including repeated inputs and zero-width tuples. -/
theorem sum_re_trace_conj_parallelInputProjector_singleton_le (k : ℕ)
    {ρ : Matrix (Fin k → X × Y) (Fin k → X × Y) ℂ} (hρ : ρ.PosSemidef) :
    ∑ y : X, (MatrixMap.conj
      (parallelInputProjector (Y := Y) k {y}) ρ).trace.re ≤ k * ρ.trace.re := by
  simp only [re_trace_conj_parallelInputProjector]
  rw [Finset.sum_comm, Matrix.trace, Complex.re_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun z _ ↦ sum_union_incidence_le (fun _ ↦ (ρ z z).re)
    (fun _ ↦ (Complex.nonneg_iff.mp hρ.diag_nonneg).1) (fun y ↦ {y}) _ (by simp) k
    fun i ↦ (z i).1

/-- The singleton-union mass bound retains an arbitrary spectator register, including
private quantum memory or a classical challenge register. -/
theorem sum_re_trace_conj_parallelInputProjector_singleton_frame_le
    {E : Type*} [Fintype E] [DecidableEq E] (k : ℕ)
    {ρ : Matrix ((Fin k → X × Y) × E) ((Fin k → X × Y) × E) ℂ}
    (hρ : ρ.PosSemidef) :
    ∑ y : X, (MatrixMap.conj (parallelInputProjector (Y := Y) k {y} ⊗ₖ
      (1 : Matrix E E ℂ)) ρ).trace.re ≤ k * ρ.trace.re := by
  simp_rw [MatrixMap.trace_conj_kronecker_one_apply]
  exact (sum_re_trace_conj_parallelInputProjector_singleton_le k hρ.traceRight).trans_eq
    (by rw [MatrixMap.trace_traceRight])

/-- If every fixed input lies in a sampled disagreement set with weighted incidence at most
`δ`, a width-`k` query has expected union weight at most `k * δ` times the input trace.
The same input operator is used for every sampled set: it is independent of the sampled
challenge. The nonnegative weights need not be normalized. -/
theorem sum_mul_re_trace_conj_parallelInputProjector_le {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (S : Ω → Set X) (δ : ℝ)
    (hS : ∀ x, ∑ ω, Set.indicator (S ω) (fun _ ↦ w ω) x ≤ δ) (k : ℕ)
    {ρ : Matrix (Fin k → X × Y) (Fin k → X × Y) ℂ} (hρ : ρ.PosSemidef) :
    ∑ ω, w ω * (MatrixMap.conj (parallelInputProjector (Y := Y) k (S ω)) ρ).trace.re ≤
      k * δ * ρ.trace.re := by
  classical
  simp only [re_trace_conj_parallelInputProjector, Finset.mul_sum]
  rw [Finset.sum_comm, Matrix.trace, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ ↦ ?_
  have hz := sum_union_incidence_le w hw S δ
    (fun x ↦ by simpa only [Set.indicator_apply] using hS x) k (fun i ↦ (z i).1)
  have hn : 0 ≤ (ρ z z).re := (Complex.nonneg_iff.mp hρ.diag_nonneg).1
  simpa only [Finset.sum_mul, ite_mul, zero_mul, mul_ite, mul_zero, diag_apply] using
    mul_le_mul_of_nonneg_right hz hn

/-- The expected query-union mass bound with an arbitrary spectator. A pointwise incidence
bound `δ = s / card X` gives the usual `k * s / card X` estimate for hidden reprogramming
points independent of the pre-query state. -/
theorem sum_mul_re_trace_conj_parallelInputProjector_frame_le
    {Ω E : Type*} [Fintype Ω] [Fintype E] [DecidableEq E]
    (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (S : Ω → Set X) (δ : ℝ)
    (hS : ∀ x, ∑ ω, Set.indicator (S ω) (fun _ ↦ w ω) x ≤ δ) (k : ℕ)
    {ρ : Matrix ((Fin k → X × Y) × E) ((Fin k → X × Y) × E) ℂ}
    (hρ : ρ.PosSemidef) :
    ∑ ω, w ω * (MatrixMap.conj (parallelInputProjector (Y := Y) k (S ω) ⊗ₖ
      (1 : Matrix E E ℂ)) ρ).trace.re ≤ k * δ * ρ.trace.re := by
  simp_rw [MatrixMap.trace_conj_kronecker_one_apply]
  exact (sum_mul_re_trace_conj_parallelInputProjector_le w hw S δ hS k hρ.traceRight).trans_eq
    (by rw [MatrixMap.trace_traceRight])

end projectors

section disagreement

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [AddCommGroup Y]

/-- Two oracle functions agreeing outside `S` have parallel-unitary difference supported
on tuples with a query in `S`. -/
theorem parallelOracleUnitary_sub_eq_mul_projector (H H' : X → Y) (k : ℕ) (S : Set X)
    (h : ∀ x ∉ S, H x = H' x) :
    parallelOracleUnitary H k - parallelOracleUnitary H' k =
      (parallelOracleUnitary H k - parallelOracleUnitary H' k) *
        parallelInputProjector (Y := Y) k S := by
  classical
  ext a b
  simp only [Matrix.sub_apply, Matrix.mul_diagonal, parallelInputProjector]
  by_cases hb : ∃ i, (b i).1 ∈ S
  · simp [hb]
  · have he : parallelOracleEquiv H k b = parallelOracleEquiv H' k b := by
      ext i <;> simp [h _ (fun hi ↦ hb ⟨i, hi⟩)]
    simp [parallelOracleUnitary, basisMatrix, hb, he]

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- A parallel-round disagreement, with any spectator register, has squared Kraus weight
at most four times its input weight on the union of slots querying `S`. -/
theorem re_trace_parallel_disagreement_le (H H' : X → Y) (k : ℕ) (S : Set X)
    (h : ∀ x ∉ S, H x = H' x)
    {ρ : Matrix ((Fin k → X × Y) × E) ((Fin k → X × Y) × E) ℂ}
    (hρ : ρ.PosSemidef) :
    (MatrixMap.conj ((parallelOracleUnitary H k - parallelOracleUnitary H' k) ⊗ₖ
      (1 : Matrix E E ℂ)) ρ).trace.re ≤
      4 * (MatrixMap.conj (parallelInputProjector (Y := Y) k S ⊗ₖ
        (1 : Matrix E E ℂ)) ρ).trace.re := by
  simp_rw [MatrixMap.trace_conj_kronecker_one_apply]
  exact MatrixMap.re_trace_conj_sub_le_of_support _ _ _
    (Matrix.mem_unitaryGroup_iff'.mp (parallelOracleUnitary_mem_unitaryGroup H k))
    (Matrix.mem_unitaryGroup_iff'.mp (parallelOracleUnitary_mem_unitaryGroup H' k))
    (parallelOracleUnitary_sub_eq_mul_projector H H' k S h) hρ.traceRight

/-- Reprogramming one parallel round changes the square root of the acceptance weight by
at most the square root of four times the disagreement-union weight. The common finishing
map can include all subsequent oracle-dependent computation after fixing the challenge data. -/
theorem rpow_inv_two_parallel_reprogramming_le {C : Type*} [Fintype C]
    (H H' : X → Y) (k : ℕ) (S : Set X) (h : ∀ x ∉ S, H x = H' x)
    (Φ : MatrixMap ((Fin k → X × Y) × E) C) (hΦ : Φ.IsCP) (hT : Φ.IsTNI)
    {ρ : Matrix ((Fin k → X × Y) × E) ((Fin k → X × Y) × E) ℂ}
    (hρ : ρ.PosSemidef) :
    ENNReal.ofReal (Φ (MatrixMap.conj (parallelOracleUnitary H k ⊗ₖ
      (1 : Matrix E E ℂ)) ρ)).trace.re ^ (2⁻¹ : ℝ) ≤
      ENNReal.ofReal (Φ (MatrixMap.conj (parallelOracleUnitary H' k ⊗ₖ
        (1 : Matrix E E ℂ)) ρ)).trace.re ^ (2⁻¹ : ℝ) +
      (4 * ENNReal.ofReal (MatrixMap.conj
        (parallelInputProjector (Y := Y) k S ⊗ₖ (1 : Matrix E E ℂ)) ρ).trace.re) ^
          (2⁻¹ : ℝ) := by
  have hf := MatrixMap.finish_comparison (fun _ : Unit ↦ Φ) (fun _ ↦ hΦ) (fun _ ↦ hT)
    hρ (fun _ ↦ parallelOracleUnitary H k ⊗ₖ (1 : Matrix E E ℂ))
      (fun _ ↦ parallelOracleUnitary H' k ⊗ₖ (1 : Matrix E E ℂ))
  simp only [tsum_fintype, Finset.univ_unique, Finset.sum_singleton] at hf
  refine hf.trans (add_le_add le_rfl (ENNReal.rpow_le_rpow ?_ (by norm_num)))
  rw [← sub_kronecker_eq, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (re_trace_parallel_disagreement_le H H' k S h hρ)

end disagreement

end Quantum
