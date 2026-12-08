/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import VCVio.Quantum.Comp.Potential
public import VCVio.Quantum.Comp.HistoryHybrid
public import Mathlib.Data.Matrix.ColumnRowPartitioned
import all VCVio.Quantum.Comp.HistoryRun
import VCVio.Quantum.Comp.RowWeight

/-!
# Potentials along history runs

A history run (`Quantum.QuantumRuntime.runWithRuntimeHistory`) answers each call with a
subinstrument chosen by the classical history. This file telescopes a potential `Φ_h = K_hᴴ K_h`
that depends on that history along the run, and shows that a second potential which is zero
stays zero.

* `Quantum.QuantumRuntime.historyArrivalWeight`: the weight of the inputs of all calls of a
  history run, summed over its paths. `tsum_rankPrefix_branchWeight_eq` identifies it with the
  rank-prefix weights of the selected calls, summed over all ranks, and `tsum_rankKrausWeight_eq`
  does so for `Quantum.QuantumRuntime.rankKrausWeight`.
* `Quantum.QuantumRuntime.historyArrivalWeight_add_finalPotential_le`: if every call pays its
  weight `wt` out of the drop of the potential plus a charge `c`, then the weights of a run plus
  its terminal potential are at most the initial potential plus the charges. The variant
  `historyArrivalWeight_add_finalPotential_le_of_zero` asks for the per-call condition only on
  inputs where a second potential `K₀` vanishes, and `historyArrivalWeight_le_potential` drops
  the terminal potential.
* `Quantum.QuantumRuntime.PreservesZeroPotential`: steps that keep `K₀` at zero.
  `potential_rankPrefix_branch_eq_zero` and `potential_runWithRuntimeHistory_branch_eq_zero` carry
  a zero potential to every arrival and every leaf of a run against any program.
* `Quantum.QuantumRuntime.potential_eq_zero_iff`: on a positive semidefinite `σ`, the potential
  vanishes exactly when `σ (1 ⊗ Kᴴ) = 0`. `potential_conj_eq_zero_of_mul_eq` and
  `potential_conj_eq_zero_of_commute` show that a Kraus step intertwined with `1 ⊗ K` keeps it at
  zero, and `potential_kronecker_single_eq_zero` that an operator killing `|d⟩` has zero
  potential on `ρ ⊗ |d⟩⟨d|`.
* `Quantum.QuantumRuntime.potential_conj_le_of_commute` and
  `tsum_potential_branch_le_of_commute`: contractions and subinstruments commuting with `1 ⊗ K`
  do not increase the potential of `K`; `potential_sqrt_smul` scales it, and `potential_one` is
  the trace.

All weights take values in `ℝ≥0∞` and are nonnegative. When the runs depend on a key, the
inequalities are proved per key and averaged outside the runs; signed terms are compared only
after that average.
-/

public section

open IPFunctor Matrix
open scoped ENNReal ComplexOrder Kronecker

namespace Quantum.QuantumRuntime

universe u v u₁ v₁ w z t t'

/-! ## Zero potentials -/

section zero

variable {D Z : Type*} [Fintype D] [Fintype Z] (K : Matrix Z D ℂ)

/-- The potential of the zero operator is zero. -/
@[simp]
theorem potential_zero {A : Type*} [Fintype A] :
    potential K (0 : Matrix (A × D) (A × D) ℂ) = 0 := by
  simp [potential]

/-- The zero potential vanishes on every operator. -/
@[simp]
theorem potential_zero_left {A : Type*} [Fintype A] (ρ : Matrix (A × D) (A × D) ℂ) :
    potential (0 : Matrix Z D ℂ) ρ = 0 := by
  classical
  simp [potential_eq]

/-- The potential is additive on summable families of positive semidefinite operators. -/
theorem potential_tsum {A ι : Type*} [Fintype A] {g : ι → Matrix (A × D) (A × D) ℂ}
    (hg : Summable g) (hpos : ∀ b, (g b).PosSemidef) :
    potential K (∑' b, g b) = ∑' b, potential K (g b) := by
  classical
  simp only [potential, MatrixMap.amplifyLeft_conj]
  exact (MatrixMap.isCP_conj _).ofReal_trace_re_tsum hg hpos

private theorem re_trace_one_kronecker_mul_nonneg {A : Type*} [Fintype A] [DecidableEq A]
    (K : Matrix Z D ℂ) {ρ : Matrix (A × D) (A × D) ℂ} (hρ : ρ.PosSemidef) :
    0 ≤ (((1 : Matrix A A ℂ) ⊗ₖ (Kᴴ * K)) * ρ).trace.re := by
  have h := (Complex.le_def.1
    (hρ.mul_mul_conjTranspose_same ((1 : Matrix A A ℂ) ⊗ₖ K)).trace_nonneg).1
  rwa [trace_mul_comm, ← Matrix.mul_assoc, conjTranspose_kronecker, conjTranspose_one,
    ← mul_kronecker_mul, Matrix.one_mul] at h

/-- The potential of a stacked operator `[K₁; K₂]` is the sum of the two potentials. -/
theorem potential_fromRows {Z₁ Z₂ A : Type*} [Fintype Z₁] [Fintype Z₂] [Fintype A]
    (K₁ : Matrix Z₁ D ℂ) (K₂ : Matrix Z₂ D ℂ) {ρ : Matrix (A × D) (A × D) ℂ}
    (hρ : ρ.PosSemidef) :
    potential (Matrix.fromRows K₁ K₂) ρ = potential K₁ ρ + potential K₂ ρ := by
  classical
  rw [potential_eq, potential_eq, potential_eq,
    ← ENNReal.ofReal_add (re_trace_one_kronecker_mul_nonneg K₁ hρ)
      (re_trace_one_kronecker_mul_nonneg K₂ hρ),
    conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows, kronecker_add,
    Matrix.add_mul, trace_add, Complex.add_re]

/-- **Potential of a composite**: the potential at an outcome of `p.bind q` adds up over the
outcomes of `p`. -/
theorem potential_branch_bind {X ι κ : Type*} [Fintype X] {S : ι → Type*} [∀ b, Fintype (S b)]
    {T : κ → Type*} [∀ c, Fintype (T c)] (p : DSubInstrument X ι S)
    (q : ∀ b, DSubInstrument (S b) κ (fun c => T c × D)) (c : κ) {ρ : Matrix X X ℂ}
    (hρ : ρ.PosSemidef) :
    potential K ((p.bind q).branch c ρ) = ∑' b, potential K ((q b).branch c (p.branch b ρ)) := by
  rw [DSubInstrument.branch_bind_apply]
  refine potential_tsum _ ?_ fun b =>
    (q b).posSemidef_branch_apply c (p.posSemidef_branch_apply b hρ)
  simpa only [LinearMap.comp_apply] using
    (p.isCPTNIFamily.comp_eval (fun b => (q b).isCPTNIFamily) c).summable_apply ρ

/-- The potentials at all outcomes of `p.bind q` add up over the outcomes of `p`. -/
theorem tsum_potential_branch_bind {X ι κ : Type*} [Fintype X] {S : ι → Type*}
    [∀ b, Fintype (S b)] {T : κ → Type*} [∀ c, Fintype (T c)] (K' : κ → Matrix Z D ℂ)
    (p : DSubInstrument X ι S) (q : ∀ b, DSubInstrument (S b) κ (fun c => T c × D))
    {ρ : Matrix X X ℂ} (hρ : ρ.PosSemidef) :
    ∑' c, potential (K' c) ((p.bind q).branch c ρ) =
      ∑' b, ∑' c, potential (K' c) ((q b).branch c (p.branch b ρ)) := by
  rw [tsum_comm]
  exact tsum_congr fun c => potential_branch_bind (K' c) p q c hρ

/-- **Zero potential.** On a positive semidefinite `σ`, `tr ((1 ⊗ Kᴴ K) σ) = 0` exactly when
`σ (1 ⊗ Kᴴ) = 0`. -/
theorem potential_eq_zero_iff {A : Type*} [Fintype A] [DecidableEq A]
    {σ : Matrix (A × D) (A × D) ℂ} (hσ : σ.PosSemidef) :
    potential K σ = 0 ↔ σ * ((1 : Matrix A A ℂ) ⊗ₖ Kᴴ) = 0 := by
  have hk : ((1 : Matrix A A ℂ) ⊗ₖ K)ᴴ = (1 : Matrix A A ℂ) ⊗ₖ Kᴴ := by
    rw [conjTranspose_kronecker, conjTranspose_one]
  have hM := hσ.mul_mul_conjTranspose_same ((1 : Matrix A A ℂ) ⊗ₖ K)
  rw [potential, MatrixMap.amplifyLeft_conj, MatrixMap.conj_apply, ENNReal.ofReal_eq_zero]
  constructor
  · intro hre
    have htr : ((1 ⊗ₖ K) * σ * (1 ⊗ₖ K)ᴴ).trace = 0 :=
      Complex.ext (le_antisymm hre (Complex.le_def.1 hM.trace_nonneg).1)
        (Complex.le_def.1 hM.trace_nonneg).2.symm
    have hM0 : ((1 : Matrix A A ℂ) ⊗ₖ Kᴴ)ᴴ * σ * ((1 : Matrix A A ℂ) ⊗ₖ Kᴴ) = 0 := by
      rw [← hk, conjTranspose_conjTranspose]
      exact hM.trace_eq_zero_iff.1 htr
    have hcol (j) : σ *ᵥ (fun p => ((1 : Matrix A A ℂ) ⊗ₖ Kᴴ) p j) = 0 := by
      refine hσ.dotProduct_mulVec_zero_iff.1 (Eq.trans ?_ (congrFun (congrFun hM0 j) j))
      simp only [Matrix.mul_apply, dotProduct, mulVec, conjTranspose_apply, Pi.star_apply,
        Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    ext p j
    simpa only [Matrix.mul_apply, kroneckerMap_apply, conjTranspose_apply, RCLike.star_def,
      Matrix.zero_apply, mulVec, dotProduct, Pi.zero_apply] using congrFun (hcol j) p
  · intro h0
    rw [hk, Matrix.mul_assoc, h0, Matrix.mul_zero, trace_zero, Complex.zero_re]

/-- A Hermitian `P` with zero potential on `σ` annihilates `σ` on the right: `σ (1 ⊗ P) = 0`. -/
theorem mul_one_kronecker_eq_zero_of_potential_eq_zero {A : Type*} [Fintype A] [DecidableEq A]
    (P : Matrix D D ℂ) (hP : Pᴴ = P) {σ : Matrix (A × D) (A × D) ℂ} (hσ : σ.PosSemidef)
    (h0 : potential P σ = 0) : σ * ((1 : Matrix A A ℂ) ⊗ₖ P) = 0 := by
  simpa only [hP] using (potential_eq_zero_iff P hσ).1 h0

/-- **A Kraus step intertwined with `1 ⊗ K` keeps the potential at zero**: if
`(1 ⊗ K) U = V (1 ⊗ K)`, then a zero potential on `σ` stays zero on `U σ Uᴴ`. -/
theorem potential_conj_eq_zero_of_mul_eq {J J' : Type*} [Fintype J] [DecidableEq J]
    [Fintype J'] [DecidableEq J'] (U : Matrix (J' × D) (J × D) ℂ) (V : Matrix (J' × Z) (J × Z) ℂ)
    (hU : ((1 : Matrix J' J' ℂ) ⊗ₖ K) * U = V * ((1 : Matrix J J ℂ) ⊗ₖ K))
    {σ : Matrix (J × D) (J × D) ℂ} (hσ : σ.PosSemidef) (h0 : potential K σ = 0) :
    potential K (MatrixMap.conj U σ) = 0 := by
  have h := (potential_eq_zero_iff K hσ).1 h0
  have hU' : Uᴴ * ((1 : Matrix J' J' ℂ) ⊗ₖ Kᴴ) = ((1 : Matrix J J ℂ) ⊗ₖ Kᴴ) * Vᴴ := by
    simpa only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one] using
      congrArg conjTranspose hU
  rw [MatrixMap.conj_apply, potential_eq_zero_iff K (hσ.mul_mul_conjTranspose_same U)]
  simp only [Matrix.mul_assoc]
  rw [hU', ← Matrix.mul_assoc σ, h, Matrix.zero_mul, Matrix.mul_zero]

/-- A Kraus step commuting with `1 ⊗ P` keeps the potential of `P` at zero. -/
theorem potential_conj_eq_zero_of_commute {J : Type*} [Fintype J] [DecidableEq J]
    (P : Matrix D D ℂ) (U : Matrix (J × D) (J × D) ℂ) (hU : Commute U ((1 : Matrix J J ℂ) ⊗ₖ P))
    {σ : Matrix (J × D) (J × D) ℂ} (hσ : σ.PosSemidef) (h0 : potential P σ = 0) :
    potential P (MatrixMap.conj U σ) = 0 :=
  potential_conj_eq_zero_of_mul_eq P U U hU.eq.symm hσ h0

end zero

/-! ## Contractions, scalings and commuting steps -/

section commute

open scoped Matrix.Norms.L2Operator

variable {A W : Type*} [Fintype A] [Fintype W]

/-- The potential of the identity is the trace. -/
theorem potential_one [DecidableEq W] (σ : Matrix (A × W) (A × W) ℂ) :
    potential (1 : Matrix W W ℂ) σ = ENNReal.ofReal σ.trace.re := by
  classical
  rw [potential_eq, conjTranspose_one, Matrix.one_mul, one_kronecker_one, Matrix.one_mul]

/-- A contraction commuting with `1 ⊗ K` does not increase the potential of `K`. -/
theorem potential_conj_le_of_commute [DecidableEq A] [DecidableEq W] (K : Matrix W W ℂ)
    (M : Matrix (A × W) (A × W) ℂ) (hM : ‖M‖ ≤ 1)
    (hKM : Commute ((1 : Matrix A A ℂ) ⊗ₖ K) M) {σ : Matrix (A × W) (A × W) ℂ}
    (hσ : σ.PosSemidef) : potential K (MatrixMap.conj M σ) ≤ potential K σ := by
  simp only [potential, MatrixMap.amplifyLeft_conj]
  exact ENNReal.ofReal_le_ofReal (re_trace_conj_conj_le_of_commute hM hKM hσ)

/-- The potential of a scaled operator `√c • K` is `c` times the potential of `K`. -/
theorem potential_sqrt_smul (c : ℝ) (hc : 0 ≤ c) {Z : Type*} [Fintype Z]
    (K : Matrix Z W ℂ) (ρ : Matrix (A × W) (A × W) ℂ) :
    potential (((√c : ℝ) : ℂ) • K) ρ = ENNReal.ofReal c * potential K ρ := by
  classical
  rw [potential_eq, potential_eq, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, kronecker_smul, Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.star_def,
    Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hc, Complex.re_ofReal_mul,
    ENNReal.ofReal_mul hc]

/-- An operator killing `|d⟩` has zero potential on `ρ ⊗ |d⟩⟨d|`. -/
theorem potential_kronecker_single_eq_zero [DecidableEq W] {Z : Type*} [Fintype Z]
    (K : Matrix Z W ℂ) (d : W) (hK : K * Matrix.single d d (1 : ℂ) = 0) (ρ : Matrix A A ℂ) :
    potential K (ρ ⊗ₖ Matrix.single d d 1) = 0 := by
  classical
  rw [potential_eq, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc, hK, Matrix.mul_zero,
    kronecker_zero, trace_zero, Complex.zero_re, ENNReal.ofReal_zero]

/-- The outputs of a subinstrument whose Kraus operators commute with `1 ⊗ K` carry at most the
potential of `K` of its input. -/
theorem tsum_potential_branch_le_of_commute [DecidableEq A] {R : Type*}
    (S : SubInstrument (A × W) (A × W) R) (F : R → Matrix (A × W) (A × W) ℂ)
    (hS : ∀ r, S.branch r = MatrixMap.conj (F r)) (K : Matrix W W ℂ)
    (hF : ∀ r, Commute (F r) ((1 : Matrix A A ℂ) ⊗ₖ K)) {σ : Matrix (A × W) (A × W) ℂ}
    (hσ : σ.PosSemidef) : ∑' r, potential K (MatrixMap.conj (F r) σ) ≤ potential K σ := by
  have h (r : R) : potential K (MatrixMap.conj (F r) σ) =
      ENNReal.ofReal (S.branch r (MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ K) σ)).trace.re := by
    rw [potential, MatrixMap.amplifyLeft_conj, hS, ← LinearMap.comp_apply,
      ← MatrixMap.conj_mul, ← (hF r).eq, MatrixMap.conj_mul, LinearMap.comp_apply]
  simp only [h]
  refine (S.isCPTNIFamily.tsum_ofReal_trace_re_le ?_).trans_eq ?_
  · rw [MatrixMap.conj_apply]
    exact hσ.mul_mul_conjTranspose_same _
  · rw [potential, MatrixMap.amplifyLeft_conj]

end commute

/-! ## Arrival weights of a history run -/

variable {spec : QuantumOracleSpec.{u₁, v₁}} {L : LocalSig.{u, v}} {X : QReg → Type w}
  {H : Type z} {A D : QReg}
  (I : L.Interp)
  (localHistory : ∀ {B : QReg} (o : L.Op B), L.Outcome o → H → H)
  (queryHistory : ∀ i, spec.Result i → H → H)
  (σ₀ : SubState D)
  (s : ∀ (_ : H) i, SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i))

/-- **Arrival weight of a history run.** For a weight `wt h i` on the inputs of calls of port `i`
at history `h`, the sum over the paths of `x`, run with the steps `s` chosen by the history, of
the weights of the inputs of all its calls. The value does not depend on `σ₀`, which only
completes the runtime structure. -/
noncomputable def historyArrivalWeight
    (wt : H → ∀ i, Matrix (spec.In i × D) (spec.In i × D) ℂ → ℝ≥0∞)
    (x : QuantumComp L spec X A) (h : H) (ρ : Matrix (A × D) (A × D) ℂ) : ℝ≥0∞ :=
  IFreeM.fold (P := QuantumComp.toIPFunctor L spec)
    (D := fun A => H → Matrix (A × D) (A × D) ℂ → ℝ≥0∞)
    (fun _ _ _ _ => 0)
    (fun _ cmd next => match cmd with
      | .prim o => fun h ρ =>
        ∑' b, next (ULift.up b) (localHistory o b h) (((I o).frame D).branch b ρ)
      | .query i E e => fun h ρ => wt h i (callInput e D ρ) +
        ∑' r, next (ULift.up r) (queryHistory i r h)
          (((QuantumRuntime.mk D σ₀ (s h)).queryStep i E e).branch r ρ)) x h ρ

section weight

variable (wt : H → ∀ i, Matrix (spec.In i × D) (spec.In i × D) ℂ → ℝ≥0∞)

/-- A finished path makes no call. -/
@[simp]
theorem historyArrivalWeight_pure (y : X A) (h : H) (ρ : Matrix (A × D) (A × D) ℂ) :
    historyArrivalWeight I localHistory queryHistory σ₀ s wt
      (QuantumComp.pure (L := L) (spec := spec) y) h ρ = 0 := by
  unfold historyArrivalWeight
  rfl

/-- A local operation passes its outcome to the history of the continuation. -/
theorem historyArrivalWeight_primBind (o : L.Op A)
    (k : (b : L.Outcome o) → QuantumComp L spec X (L.next o b)) (h : H)
    (ρ : Matrix (A × D) (A × D) ℂ) :
    historyArrivalWeight I localHistory queryHistory σ₀ s wt (QuantumComp.primBind o k) h ρ =
      ∑' b, historyArrivalWeight I localHistory queryHistory σ₀ s wt (k b)
        (localHistory o b h) (((I o).frame D).branch b ρ) := by
  unfold historyArrivalWeight
  rfl

/-- A call contributes the weight of its input, then the continuations run on its outputs. -/
theorem historyArrivalWeight_queryBind (i : spec.Port) (E : QReg) (e : A ≃ spec.In i × E)
    (k : spec.Result i → QuantumComp L spec X (QReg.of (spec.Out i × E))) (h : H)
    (ρ : Matrix (A × D) (A × D) ℂ) :
    historyArrivalWeight I localHistory queryHistory σ₀ s wt (QuantumComp.queryBind i E e k) h ρ =
      wt h i (callInput e D ρ) + ∑' r, historyArrivalWeight I localHistory queryHistory σ₀ s wt
        (k r) (queryHistory i r h)
          (((QuantumRuntime.mk D σ₀ (s h)).queryStep i E e).branch r ρ) := by
  unfold historyArrivalWeight
  rfl

/-- Arrival weights are additive in the weight. -/
theorem historyArrivalWeight_add (wt' : H → ∀ i, Matrix (spec.In i × D) (spec.In i × D) ℂ → ℝ≥0∞)
    (x : QuantumComp L spec X A) (h : H) (ρ : Matrix (A × D) (A × D) ℂ) :
    historyArrivalWeight I localHistory queryHistory σ₀ s (fun h i σ => wt h i σ + wt' h i σ)
        x h ρ =
      historyArrivalWeight I localHistory queryHistory σ₀ s wt x h ρ +
        historyArrivalWeight I localHistory queryHistory σ₀ s wt' x h ρ := by
  induction x using QuantumComp.inductionOn generalizing h with
  | pure _ _ => simp
  | primBind _ o k ih => simp only [historyArrivalWeight_primBind, ih, tsum_add]
  | queryBind _ i E e k ih =>
    simp only [historyArrivalWeight_queryBind, ih, tsum_add]
    ring

/-- Arrival weights are monotone in the weight on positive semidefinite inputs. -/
theorem historyArrivalWeight_mono
    {wt' : H → ∀ i, Matrix (spec.In i × D) (spec.In i × D) ℂ → ℝ≥0∞}
    (hle : ∀ h i (σ : Matrix (spec.In i × D) (spec.In i × D) ℂ), σ.PosSemidef →
      wt h i σ ≤ wt' h i σ)
    (x : QuantumComp L spec X A) (h : H) {ρ : Matrix (A × D) (A × D) ℂ} (hρ : ρ.PosSemidef) :
    historyArrivalWeight I localHistory queryHistory σ₀ s wt x h ρ ≤
      historyArrivalWeight I localHistory queryHistory σ₀ s wt' x h ρ := by
  induction x using QuantumComp.inductionOn generalizing h with
  | pure _ _ => simp
  | primBind _ o k ih =>
    simp only [historyArrivalWeight_primBind]
    exact tsum_le_tsum fun b => ih b _ (((I o).frame D).posSemidef_branch_apply b hρ)
  | queryBind _ i E e k ih =>
    simp only [historyArrivalWeight_queryBind]
    exact add_le_add (hle h i _ (posSemidef_callInput e hρ)) (tsum_le_tsum fun r =>
      ih r _ (((QuantumRuntime.mk D σ₀ (s h)).queryStep i E e).posSemidef_branch_apply r hρ))

/-! ## Rank prefixes -/

private theorem tsum_ulift_eq {ι : Type t} {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    (P : M → Prop) (f : M → ℝ≥0∞) {g : ι → M} (hg : Summable g) (hP : ∀ b, P (g b))
    (hf : ∀ g' : ULift.{t'} ι → M, Summable g' → (∀ b, P (g' b)) →
      f (∑' b, g' b) = ∑' b, f (g' b)) :
    f (∑' b, g b) = ∑' b, f (g b) :=
  calc f (∑' b, g b) = f (∑' b, g (Equiv.ulift b)) := by rw [Equiv.tsum_eq Equiv.ulift g]
    _ = ∑' b, f (g (Equiv.ulift b)) :=
      hf (g ∘ Equiv.ulift) ((Equiv.ulift.summable_iff).2 hg) fun b => hP _
    _ = ∑' b, f (g b) := Equiv.tsum_eq Equiv.ulift fun b => f (g b)

/-- **Selected ranks enumerate the arrivals.** For a weight additive on summable families of
positive semidefinite inputs, the weights of the rank prefixes of the selected calls, summed over
all ranks, are the arrival weight restricted to the selected ports. -/
theorem tsum_rankPrefix_branchWeight_eq (select : spec.Port → Bool)
    (additive : ∀ h i {ι : Type (max v v₁)} (g : ι → Matrix (spec.In i × D) (spec.In i × D) ℂ),
      Summable g → (∀ b, (g b).PosSemidef) → wt h i (∑' b, g b) = ∑' b, wt h i (g b))
    (x : QuantumComp L spec X A) (h : H) {ρ : Matrix (A × D) (A × D) ℂ} (hρ : ρ.PosSemidef) :
    ∑' n, (QuantumComp.rankPrefix D select localHistory queryHistory
        (fun o _ => (I o).frame D) (fun i E e h => (QuantumRuntime.mk D σ₀ (s h)).queryStep i E e)
        x h n).branchWeight (fun a ρ => wt a.history a.port (callInput a.expose D ρ)) ρ =
      historyArrivalWeight I localHistory queryHistory σ₀ s
        (fun h i σ => if select i then wt h i σ else 0) x h ρ := by
  classical
  have zero h i : wt h i 0 = 0 := by
    simpa using additive h i (fun _ : PEmpty => 0) summable_zero (fun b => b.elim)
  have addL {B : QReg} (o : L.Op B) (a : QueryArrival spec H)
      (g : L.Outcome o → Matrix (a.input × D) (a.input × D) ℂ) (hg : Summable g)
      (hpos : ∀ b, (g b).PosSemidef) : wt a.history a.port (callInput a.expose D (∑' b, g b)) =
        ∑' b, wt a.history a.port (callInput a.expose D (g b)) := by
    rw [MatrixMap.map_tsum _ hg]
    exact tsum_ulift_eq (fun σ => σ.PosSemidef) (wt a.history a.port)
      (MatrixMap.summable_comp _ hg) (fun b => posSemidef_callInput a.expose (hpos b))
      fun (g' : ULift.{v₁} (L.Outcome o) → _) hg' hP => additive _ _ g' hg' hP
  have addQ (j : spec.Port) (a : QueryArrival spec H)
      (g : spec.Result j → Matrix (a.input × D) (a.input × D) ℂ) (hg : Summable g)
      (hpos : ∀ b, (g b).PosSemidef) : wt a.history a.port (callInput a.expose D (∑' b, g b)) =
        ∑' b, wt a.history a.port (callInput a.expose D (g b)) := by
    rw [MatrixMap.map_tsum _ hg]
    exact tsum_ulift_eq (fun σ => σ.PosSemidef) (wt a.history a.port)
      (MatrixMap.summable_comp _ hg) (fun b => posSemidef_callInput a.expose (hpos b))
      fun (g' : ULift.{v} (spec.Result j) → _) hg' hP => additive _ _ g' hg' hP
  induction x using QuantumComp.inductionOn generalizing h with
  | pure _ _ =>
    simp only [QuantumComp.rankPrefix_pure, DSubInstrument.branchWeight_eq_tsum,
      DSubInstrument.branch_fail, Pi.zero_apply, LinearMap.zero_apply, map_zero, zero, tsum_zero,
      historyArrivalWeight_pure]
  | primBind B o k ih =>
    simp only [QuantumComp.rankPrefix_primBind, historyArrivalWeight_primBind]
    simp only [DSubInstrument.branchWeight_bind _ _
      (fun a ρ => wt a.history a.port (callInput a.expose D ρ)) (fun a => addL o a) hρ]
    rw [tsum_comm]
    exact tsum_congr fun b => ih b _ (((I o).frame D).posSemidef_branch_apply b hρ)
  | queryBind B i E e k ih =>
    have hr r := ((QuantumRuntime.mk D σ₀ (s h)).queryStep i E e).posSemidef_branch_apply r hρ
    simp only [QuantumComp.rankPrefix_queryBind, historyArrivalWeight_queryBind]
    cases hs : select i with
    | false =>
      simp only [Bool.false_and, Bool.false_eq_true, ite_false, Bool.toNat_false, Nat.sub_zero,
        zero_add, DSubInstrument.branchWeight_bind _ _
          (fun a ρ => wt a.history a.port (callInput a.expose D ρ)) (fun a => addQ i a) hρ]
      rw [tsum_comm]
      exact tsum_congr fun r => ih r _ (hr r)
    | true =>
      rw [tsum_eq_zero_add' CompleteLattice.summable]
      simp only [Bool.true_and, beq_self_eq_true, ite_true, Nat.succ_ne_zero, beq_iff_eq,
        ite_false, Bool.toNat_true, Nat.add_sub_cancel,
        DSubInstrument.branchWeight_bind _ _
          (fun a ρ => wt a.history a.port (callInput a.expose D ρ)) (fun a => addQ i a) hρ]
      rw [tsum_comm, DSubInstrument.branchWeight_ret _ _ (fun a => by simp [zero])]
      exact congrArg (wt h i (callInput e D ρ) + ·) (tsum_congr fun r => ih r _ (hr r))

/-- **Rank Kraus weights enumerate the arrivals.** The Kraus difference weights of the selected
calls of the reference history run, summed over all ranks, are its arrival weight for the Kraus
weight restricted to the selected ports. -/
theorem tsum_rankKrausWeight_eq (select : spec.Port → Bool)
    (F : ∀ (_ : H) i, spec.Result i → Matrix (spec.Out i × D) (spec.In i × D) ℂ)
    (x : QuantumComp L spec X A) (h : H) {ρ : Matrix (A × D) (A × D) ℂ} (hρ : ρ.PosSemidef) :
    ∑' n, rankKrausWeight I select localHistory queryHistory σ₀ (s₀ := s) F x h ρ n =
      historyArrivalWeight I localHistory queryHistory σ₀ s
        (fun h i σ => if select i then krausWeight (F h) i σ else 0) x h ρ := by
  have hF : arrivalKrausWeight F = fun a ρ => krausWeight (F a.history) a.port
      (callInput a.expose D ρ) := by
    funext a ρ
    exact arrivalKrausWeight_eq F a ρ
  simp only [rankKrausWeight_eq, hF]
  refine tsum_rankPrefix_branchWeight_eq I localHistory queryHistory σ₀ s
    (fun h i σ => krausWeight (F h) i σ) select (fun h i _ g hg hpos => ?_) x h hρ
  simp only [krausWeight]
  rw [tsum_comm]
  exact tsum_congr fun r => (MatrixMap.isCP_conj _).ofReal_trace_re_tsum hg hpos

end weight

/-! ## Zero potentials along a run -/

/-- **Steps that keep a zero potential.** Every local outcome and every branch of every step
sends a positive semidefinite input with zero potential `K₀ h` to one with zero potential at the
extended history. -/
structure PreservesZeroPotential {Z : Type*} [Fintype Z] (K₀ : H → Matrix Z D ℂ) : Prop where
  /-- The history update of a local outcome keeps the potential at zero. -/
  local_eq_zero : ∀ {B : QReg} (o : L.Op B) b h (ρ : Matrix (L.next o b × D) (L.next o b × D) ℂ),
    ρ.PosSemidef → potential (K₀ h) ρ = 0 → potential (K₀ (localHistory o b h)) ρ = 0
  /-- Every branch of a step keeps the potential at zero. -/
  step_eq_zero : ∀ h i r (σ : Matrix (spec.In i × D) (spec.In i × D) ℂ), σ.PosSemidef →
    potential (K₀ h) σ = 0 → potential (K₀ (queryHistory i r h)) ((s h i).branch r σ) = 0

variable {I localHistory queryHistory σ₀ s} {Z : Type*} [Fintype Z] {K₀ : H → Matrix Z D ℂ}

/-- A framed local outcome keeps a preserved potential at zero. -/
theorem PreservesZeroPotential.frame_eq_zero
    (inv : PreservesZeroPotential (L := L) localHistory queryHistory s K₀)
    {B : QReg} (o : L.Op B) (b : L.Outcome o) (h : H) {ρ : Matrix (B × D) (B × D) ℂ}
    (hρ : ρ.PosSemidef) (h0 : potential (K₀ h) ρ = 0) :
    potential (K₀ (localHistory o b h)) (((I o).frame D).branch b ρ) = 0 :=
  inv.local_eq_zero o b h _ (((I o).frame D).posSemidef_branch_apply b hρ)
    (tsum_eq_zero_iff.1 (nonpos_iff_eq_zero.1
      ((tsum_potential_frame_le (K₀ h) (I o) hρ).trans_eq h0)) b)

/-- A branch of a call keeps a preserved potential at zero. -/
theorem PreservesZeroPotential.queryStep_eq_zero
    (inv : PreservesZeroPotential (L := L) localHistory queryHistory s K₀)
    {B : QReg} (i : spec.Port) (E : QReg) (e : B ≃ spec.In i × E) (r : spec.Result i) (h : H)
    {ρ : Matrix (B × D) (B × D) ℂ} (hρ : ρ.PosSemidef) (h0 : potential (K₀ h) ρ = 0) :
    potential (K₀ (queryHistory i r h))
      (((QuantumRuntime.mk D σ₀ (s h)).queryStep i E e).branch r ρ) = 0 := by
  refine (potential_queryStep (QuantumRuntime.mk D σ₀ (s h)) _ i E e r ρ).trans ?_
  exact inv.step_eq_zero h i r _ (posSemidef_callInput e hρ) ((potential_callInput _ e ρ).trans h0)

variable (I σ₀) in
/-- **A zero potential stays zero up to every arrival**, against any program and any selection of
ports. -/
theorem potential_rankPrefix_branch_eq_zero
    (inv : PreservesZeroPotential (L := L) localHistory queryHistory s K₀)
    (select : spec.Port → Bool) (x : QuantumComp L spec X A) (h : H) (n : ℕ)
    {ρ : Matrix (A × D) (A × D) ℂ} (hρ : ρ.PosSemidef) (h0 : potential (K₀ h) ρ = 0)
    (a : QueryArrival spec H) :
    potential (K₀ a.history) ((QuantumComp.rankPrefix D select localHistory queryHistory
      (fun o _ => (I o).frame D) (fun i E e h => (QuantumRuntime.mk D σ₀ (s h)).queryStep i E e)
      x h n).branch a ρ) = 0 := by
  classical
  induction x using QuantumComp.inductionOn generalizing h n with
  | pure _ _ =>
    simp only [QuantumComp.rankPrefix_pure, DSubInstrument.branch_fail, Pi.zero_apply,
      LinearMap.zero_apply, potential_zero]
  | primBind B o k ih =>
    rw [QuantumComp.rankPrefix_primBind, potential_branch_bind _ _ _ _ hρ]
    exact tsum_eq_zero_iff.2 fun b => ih b _ _ (((I o).frame D).posSemidef_branch_apply b hρ)
      (inv.frame_eq_zero o b h hρ h0)
  | queryBind B i E e k ih =>
    rw [QuantumComp.rankPrefix_queryBind]
    split
    · by_cases ha : a = ⟨h, B, i, E, e⟩
      · subst ha
        rwa [DSubInstrument.branch_ret_self]
      · rw [DSubInstrument.branch_ret_of_ne _ ha, LinearMap.zero_apply, potential_zero]
    · rw [potential_branch_bind _ _ _ _ hρ]
      exact tsum_eq_zero_iff.2 fun r => ih r _ _
        (((QuantumRuntime.mk D σ₀ (s h)).queryStep i E e).posSemidef_branch_apply r hρ)
        (inv.queryStep_eq_zero i E e r h hρ h0)

private theorem tsum_finalPotential_eq_zero
    (inv : PreservesZeroPotential (L := L) localHistory queryHistory s K₀)
    (x : QuantumComp L spec X A) (h : H) {ρ : Matrix (A × D) (A × D) ℂ} (hρ : ρ.PosSemidef)
    (h0 : potential (K₀ h) ρ = 0) :
    ∑' b, potential (K₀ b.1) ((runWithRuntimeHistory I localHistory queryHistory σ₀ s x h).branch b
      ρ) = 0 := by
  classical
  induction x using QuantumComp.inductionOn generalizing h with
  | pure B y =>
    rw [runWithRuntimeHistory_eq]
    unfold QuantumComp.runWithHistory
    refine tsum_eq_zero_iff.2 fun b => ?_
    change potential _ ((DSubInstrument.ret (fun b : H × (Σ u, X u) => b.2.1 × D)
      (h, ⟨B, y⟩)).branch b ρ) = 0
    by_cases hb : b = (h, ⟨B, y⟩)
    · subst hb
      rwa [DSubInstrument.branch_ret_self]
    · rw [DSubInstrument.branch_ret_of_ne _ hb, LinearMap.zero_apply, potential_zero]
  | primBind B o k ih =>
    simp only [runWithRuntimeHistory_eq, QuantumComp.runWithHistory_primBind] at ih ⊢
    rw [tsum_potential_branch_bind _ _ _ hρ]
    exact tsum_eq_zero_iff.2 fun b => ih b _ (((I o).frame D).posSemidef_branch_apply b hρ)
      (inv.frame_eq_zero o b h hρ h0)
  | queryBind B i E e k ih =>
    simp only [runWithRuntimeHistory_eq, QuantumComp.runWithHistory_queryBind] at ih ⊢
    rw [tsum_potential_branch_bind _ _ _ hρ]
    exact tsum_eq_zero_iff.2 fun r => ih r _
      (((QuantumRuntime.mk D σ₀ (s h)).queryStep i E e).posSemidef_branch_apply r hρ)
      (inv.queryStep_eq_zero i E e r h hρ h0)

variable (I σ₀) in
/-- **A zero potential stays zero up to every leaf** of a history run. -/
theorem potential_runWithRuntimeHistory_branch_eq_zero
    (inv : PreservesZeroPotential (L := L) localHistory queryHistory s K₀)
    (x : QuantumComp L spec X A) (h : H) {ρ : Matrix (A × D) (A × D) ℂ} (hρ : ρ.PosSemidef)
    (h0 : potential (K₀ h) ρ = 0) (b : H × (Σ u, X u)) :
    potential (K₀ b.1) ((runWithRuntimeHistory I localHistory queryHistory σ₀ s x h).branch b ρ) =
      0 :=
  tsum_eq_zero_iff.1 (tsum_finalPotential_eq_zero inv x h hρ h0) b

/-! ## Telescoping a history potential -/

variable (I localHistory queryHistory σ₀ s) in
/-- **History potential telescoping, under a zero invariant.** Let `K h` give the potential
`Φ_h = (K h)ᴴ (K h)` at history `h`, unchanged by local outcomes. Suppose that on every positive
semidefinite input `σ` of a call of port `i` at history `h` on which the potential `K₀ h`
vanishes, the weight `wt h i σ` and the potentials of the outputs of the step at the extended
histories are at most the potential of the input plus the charge `c h i σ`. If the steps keep
`K₀` at zero and it vanishes on the initial state, then the weights of all calls plus the
potentials of the leaves of the run are at most the initial potential plus the charges. -/
theorem historyArrivalWeight_add_finalPotential_le_of_zero
    (inv : PreservesZeroPotential (L := L) localHistory queryHistory s K₀)
    {Y : Type*} [Fintype Y] (K : H → Matrix Y D ℂ)
    (hK : ∀ {B : QReg} (o : L.Op B) b h (ρ : Matrix (L.next o b × D) (L.next o b × D) ℂ),
      ρ.PosSemidef → potential (K (localHistory o b h)) ρ ≤ potential (K h) ρ)
    (wt c : H → ∀ i, Matrix (spec.In i × D) (spec.In i × D) ℂ → ℝ≥0∞)
    (step : ∀ h i (σ : Matrix (spec.In i × D) (spec.In i × D) ℂ), σ.PosSemidef →
      potential (K₀ h) σ = 0 →
      wt h i σ + ∑' r, potential (K (queryHistory i r h)) ((s h i).branch r σ) ≤
        potential (K h) σ + c h i σ)
    (x : QuantumComp L spec X A) (h : H) {ρ : Matrix (A × D) (A × D) ℂ} (hρ : ρ.PosSemidef)
    (h0 : potential (K₀ h) ρ = 0) :
    historyArrivalWeight I localHistory queryHistory σ₀ s wt x h ρ +
        ∑' b, potential (K b.1)
          ((runWithRuntimeHistory I localHistory queryHistory σ₀ s x h).branch b ρ) ≤
      potential (K h) ρ + historyArrivalWeight I localHistory queryHistory σ₀ s c x h ρ := by
  classical
  induction x using QuantumComp.inductionOn generalizing h with
  | pure B y =>
    rw [historyArrivalWeight_pure, historyArrivalWeight_pure, zero_add, add_zero,
      runWithRuntimeHistory_eq]
    unfold QuantumComp.runWithHistory
    change ∑' b, potential _ ((DSubInstrument.ret (fun b : H × (Σ u, X u) => b.2.1 × D)
      (h, ⟨B, y⟩)).branch b ρ) ≤ _
    rw [tsum_eq_single (h, ⟨B, y⟩) fun b hb => by
      rw [DSubInstrument.branch_ret_of_ne _ hb, LinearMap.zero_apply, potential_zero],
      DSubInstrument.branch_ret_self, LinearMap.id_apply]
  | primBind B o k ih =>
    have hb b := ((I o).frame D).posSemidef_branch_apply b hρ
    simp only [historyArrivalWeight_primBind, runWithRuntimeHistory_eq,
      QuantumComp.runWithHistory_primBind] at ih ⊢
    rw [tsum_potential_branch_bind (fun c : H × (Σ u, X u) => K c.1) _ _ hρ, ← tsum_add]
    calc _ ≤ ∑' b, (potential (K (localHistory o b h)) (((I o).frame D).branch b ρ) +
          historyArrivalWeight I localHistory queryHistory σ₀ s c (k b) (localHistory o b h)
            (((I o).frame D).branch b ρ)) :=
          tsum_le_tsum fun b => ih b _ (hb b) (inv.frame_eq_zero o b h hρ h0)
      _ ≤ _ := by
          rw [tsum_add]
          refine add_le_add ((tsum_le_tsum fun b => hK o b h _ (hb b)).trans
            (tsum_potential_frame_le (K h) (I o) hρ)) le_rfl
  | queryBind B i E e k ih =>
    have hr r := ((QuantumRuntime.mk D σ₀ (s h)).queryStep i E e).posSemidef_branch_apply r hρ
    have h0σ : potential (K₀ h) (callInput e D ρ) = 0 := (potential_callInput _ e ρ).trans h0
    simp only [historyArrivalWeight_queryBind, runWithRuntimeHistory_eq,
      QuantumComp.runWithHistory_queryBind] at ih ⊢
    rw [tsum_potential_branch_bind (fun c : H × (Σ u, X u) => K c.1) _ _ hρ, add_assoc,
      ← tsum_add]
    calc _ ≤ wt h i (callInput e D ρ) + ∑' r,
          (potential (K (queryHistory i r h)) ((s h i).branch r (callInput e D ρ)) +
            historyArrivalWeight I localHistory queryHistory σ₀ s c (k r) (queryHistory i r h)
              (((QuantumRuntime.mk D σ₀ (s h)).queryStep i E e).branch r ρ)) := by
          refine add_le_add le_rfl (tsum_le_tsum fun r => ?_)
          exact (ih r _ (hr r) (inv.queryStep_eq_zero i E e r h hρ h0)).trans_eq
            (congrArg (· + _) (potential_queryStep (QuantumRuntime.mk D σ₀ (s h)) _ i E e r ρ))
      _ = (wt h i (callInput e D ρ) + ∑' r,
            potential (K (queryHistory i r h)) ((s h i).branch r (callInput e D ρ))) +
          ∑' r, historyArrivalWeight I localHistory queryHistory σ₀ s c (k r) (queryHistory i r h)
            (((QuantumRuntime.mk D σ₀ (s h)).queryStep i E e).branch r ρ) := by
          rw [tsum_add, add_assoc]
      _ ≤ (potential (K h) (callInput e D ρ) + c h i (callInput e D ρ)) +
          ∑' r, historyArrivalWeight I localHistory queryHistory σ₀ s c (k r) (queryHistory i r h)
            (((QuantumRuntime.mk D σ₀ (s h)).queryStep i E e).branch r ρ) :=
          add_le_add (step h i _ (posSemidef_callInput e hρ) h0σ) le_rfl
      _ = _ := by rw [potential_callInput, add_assoc]

variable (I localHistory queryHistory σ₀ s) in
/-- **History potential telescoping with the terminal potential.** If every call pays its weight
`wt` out of the drop of the history potential `K` plus the charge `c`, then the weights of all
calls plus the potentials of the leaves of the run are at most the initial potential plus the
charges. -/
theorem historyArrivalWeight_add_finalPotential_le {Y : Type*} [Fintype Y]
    (K : H → Matrix Y D ℂ)
    (hK : ∀ {B : QReg} (o : L.Op B) b h (ρ : Matrix (L.next o b × D) (L.next o b × D) ℂ),
      ρ.PosSemidef → potential (K (localHistory o b h)) ρ ≤ potential (K h) ρ)
    (wt c : H → ∀ i, Matrix (spec.In i × D) (spec.In i × D) ℂ → ℝ≥0∞)
    (step : ∀ h i (σ : Matrix (spec.In i × D) (spec.In i × D) ℂ), σ.PosSemidef →
      wt h i σ + ∑' r, potential (K (queryHistory i r h)) ((s h i).branch r σ) ≤
        potential (K h) σ + c h i σ)
    (x : QuantumComp L spec X A) (h : H) {ρ : Matrix (A × D) (A × D) ℂ} (hρ : ρ.PosSemidef) :
    historyArrivalWeight I localHistory queryHistory σ₀ s wt x h ρ +
        ∑' b, potential (K b.1)
          ((runWithRuntimeHistory I localHistory queryHistory σ₀ s x h).branch b ρ) ≤
      potential (K h) ρ + historyArrivalWeight I localHistory queryHistory σ₀ s c x h ρ :=
  historyArrivalWeight_add_finalPotential_le_of_zero I localHistory queryHistory σ₀ s
    (K₀ := fun _ => (0 : Matrix Unit D ℂ))
    ⟨fun _ _ _ ρ _ _ => potential_zero_left ρ, fun _ _ _ _ _ _ => potential_zero_left _⟩
    K hK wt c (fun h i σ hσ _ => step h i σ hσ) x h hρ (potential_zero_left ρ)

variable (I localHistory queryHistory σ₀ s) in
/-- **History potential telescoping.** If every call pays its weight `wt` out of the drop of the
history potential `K` plus the charge `c`, then the weights of all calls of the run are at most
the initial potential plus the charges. -/
theorem historyArrivalWeight_le_potential {Y : Type*} [Fintype Y]
    (K : H → Matrix Y D ℂ)
    (hK : ∀ {B : QReg} (o : L.Op B) b h (ρ : Matrix (L.next o b × D) (L.next o b × D) ℂ),
      ρ.PosSemidef → potential (K (localHistory o b h)) ρ ≤ potential (K h) ρ)
    (wt c : H → ∀ i, Matrix (spec.In i × D) (spec.In i × D) ℂ → ℝ≥0∞)
    (step : ∀ h i (σ : Matrix (spec.In i × D) (spec.In i × D) ℂ), σ.PosSemidef →
      wt h i σ + ∑' r, potential (K (queryHistory i r h)) ((s h i).branch r σ) ≤
        potential (K h) σ + c h i σ)
    (x : QuantumComp L spec X A) (h : H) {ρ : Matrix (A × D) (A × D) ℂ} (hρ : ρ.PosSemidef) :
    historyArrivalWeight I localHistory queryHistory σ₀ s wt x h ρ ≤
      potential (K h) ρ + historyArrivalWeight I localHistory queryHistory σ₀ s c x h ρ :=
  le_self_add.trans (historyArrivalWeight_add_finalPotential_le I localHistory queryHistory σ₀ s
    K hK wt c step x h hρ)

end Quantum.QuantumRuntime
