/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.Quantum.Oracle.Compressed.Readout
public import VCVio.Quantum.Oracle.Compressed.Equivalence

/-!
# Readout effects and the purified oracle

The readout `Quantum.readoutKraus p = diag(p) · compressAll` of a predicate `p` of the decompressed
database is a contraction in the effect order: its effect and the effect of the complementary
predicate sum to the identity (`Quantum.conjTranspose_readoutKraus_mul_self_add_not`), so
`1 - Rᴴ R` is positive semidefinite, also beside a spectator register
(`Quantum.posSemidef_one_sub_one_kronecker_readoutKraus`).

On a state of the compressed oracle that comes from a purified state, by compressing every cell
after tabulating the function register (`compressAll · basisMatrix Database.ofFun`), the readout
of `p` weighs each function `H` by its diagonal block, read off with the row `⟨H|` of
`Quantum.evalRow`, exactly when the total database of `H` satisfies `p`
(`Quantum.trace_conj_one_kronecker_readoutKraus_compress_purified`), and the trace itself is the
sum of all the diagonal blocks (`Quantum.trace_amplifyLeft_conj_compress_purified`).
-/

public section

open Matrix
open scoped ComplexOrder Kronecker

namespace Quantum

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- The conjugate square of the diagonal of an indicator is the diagonal itself. -/
private theorem conjTranspose_indicator_mul_self {Z : Type*} [Fintype Z] [DecidableEq Z]
    (p : Z → Prop) [DecidablePred p] :
    (diagonal (fun f => if p f then (1 : ℂ) else 0))ᴴ *
        diagonal (fun f => if p f then (1 : ℂ) else 0) =
      diagonal (fun f => if p f then 1 else 0) := by
  rw [diagonal_conjTranspose, diagonal_mul_diagonal]
  congr 1
  funext f
  split_ifs <;> simp_all

/-- Pulling a predicate of total databases back through the tabulation of functions. -/
private theorem conjTranspose_basisMatrix_mul_indicator_mul (q : Database X Y → Prop)
    [DecidablePred q] :
    (basisMatrix (Database.ofFun : (X → Y) → Database X Y))ᴴ *
        diagonal (fun f => if q f then (1 : ℂ) else 0) *
        basisMatrix (Database.ofFun : (X → Y) → Database X Y) =
      diagonal (fun H => if q (Database.ofFun H) then 1 else 0) := by
  ext H H'
  simp only [Matrix.mul_apply, conjTranspose_apply, basisMatrix_apply, diagonal_apply]
  simp [apply_ite (starRingEnd ℂ), Database.ofFun_injective.eq_iff, Finset.sum_ite_eq',
    Finset.sum_ite_eq, eq_comm]
  by_cases hH : H = H'
  · subst hH
    simp
  · simp [hH]

variable [Nonempty Y]

/-- **The readout effects of a predicate and its negation sum to the identity.** -/
theorem conjTranspose_readoutKraus_mul_self_add_not (p : Database X Y → Prop) [DecidablePred p] :
    (readoutKraus p)ᴴ * readoutKraus p + (readoutKraus (fun f => ¬ p f))ᴴ *
        readoutKraus (fun f => ¬ p f) = 1 := by
  simp only [readoutKraus, conjTranspose_mul, conjTranspose_compressAll, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (diagonal _)ᴴ, conjTranspose_indicator_mul_self,
    ← Matrix.mul_assoc (diagonal _)ᴴ, conjTranspose_indicator_mul_self (fun f => ¬ p f),
    ← Matrix.mul_add, ← Matrix.add_mul, diagonal_add]
  have hsum : (fun f => (if p f then (1 : ℂ) else 0) + if ¬ p f then 1 else 0) = fun _ => 1 := by
    funext f
    by_cases h : p f <;> simp [h]
  rw [hsum, diagonal_one, Matrix.one_mul, compressAll_mul_self]

/-- **A readout is a contraction in the effect order.** -/
theorem posSemidef_one_sub_conjTranspose_readoutKraus_mul_self (p : Database X Y → Prop)
    [DecidablePred p] :
    (1 - (readoutKraus p)ᴴ * readoutKraus p).PosSemidef := by
  rw [← conjTranspose_readoutKraus_mul_self_add_not p, add_sub_cancel_left]
  exact posSemidef_conjTranspose_mul_self _

/-- **A readout beside a spectator register is a contraction in the effect order.** -/
theorem posSemidef_one_sub_one_kronecker_readoutKraus {A : Type*} [Fintype A] [DecidableEq A]
    (p : Database X Y → Prop) [DecidablePred p] :
    (1 - ((1 : Matrix A A ℂ) ⊗ₖ readoutKraus p)ᴴ *
      ((1 : Matrix A A ℂ) ⊗ₖ readoutKraus p)).PosSemidef := by
  have split : (1 : Matrix (A × Database X Y) (A × Database X Y) ℂ) -
      (1 : Matrix A A ℂ) ⊗ₖ ((readoutKraus p)ᴴ * readoutKraus p) =
      (1 : Matrix A A ℂ) ⊗ₖ (1 - (readoutKraus p)ᴴ * readoutKraus p) := by
    ext ⟨a, f⟩ ⟨a', f'⟩
    by_cases ha : a = a' <;> by_cases hf : f = f' <;>
      simp [kroneckerMap_apply, ha, hf, mul_sub]
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul, split]
  exact PosSemidef.one.kronecker (posSemidef_one_sub_conjTranspose_readoutKraus_mul_self p)

/-- **The readout of a purified state.** Compressing a purified state and reading the predicate `p`
of the decompressed database weighs each function `H` by the trace of its diagonal block exactly
when the total database of `H` satisfies `p`. -/
theorem trace_conj_one_kronecker_readoutKraus_compress_purified {A : Type*} [Fintype A]
    [DecidableEq A] (p : Database X Y → Prop) [DecidablePred p]
    (π : Matrix (A × (X → Y)) (A × (X → Y)) ℂ) :
    (MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ readoutKraus p)
        ((MatrixMap.conj (compressAll X Y * basisMatrix Database.ofFun)).amplifyLeft A π)).trace =
      ∑ H : X → Y, if p (Database.ofFun H) then
        ((MatrixMap.conj (evalRow H)).amplifyLeft A π).trace else 0 := by
  have pull : (diagonal (fun f => if p f then (1 : ℂ) else 0) *
        basisMatrix (Database.ofFun : (X → Y) → Database X Y))ᴴ *
      (diagonal (fun f => if p f then (1 : ℂ) else 0) * basisMatrix Database.ofFun) =
      diagonal (fun H => if p (Database.ofFun H) then (1 : ℂ) else 0) := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal _)ᴴ,
      conjTranspose_indicator_mul_self, ← Matrix.mul_assoc,
      conjTranspose_basisMatrix_mul_indicator_mul]
  rw [MatrixMap.amplifyLeft_conj, ← LinearMap.comp_apply, ← MatrixMap.conj_mul,
    ← mul_kronecker_mul, Matrix.one_mul, readoutKraus, Matrix.mul_assoc,
    ← Matrix.mul_assoc (compressAll X Y), compressAll_mul_self, Matrix.one_mul,
    MatrixMap.conj_apply, trace_mul_cycle, conjTranspose_kronecker, conjTranspose_one,
    ← mul_kronecker_mul, Matrix.one_mul, pull]
  have entry (a : A) (H : X → Y) :
      ((1 : Matrix A A ℂ) ⊗ₖ diagonal (fun H => if p (Database.ofFun H) then (1 : ℂ) else 0) * π)
        (a, H) (a, H) = if p (Database.ofFun H) then π (a, H) (a, H) else 0 := by
    rw [← diagonal_one, diagonal_kronecker_diagonal, diagonal_mul]
    split_ifs <;> simp_all
  simp only [trace_amplifyLeft_conj_evalRow]
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, entry]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun H _ => ?_
  split_ifs <;> simp

/-- **Compressing a purified state preserves its trace**, which is the sum of the diagonal blocks of
all functions. -/
theorem trace_amplifyLeft_conj_compress_purified {A : Type*} [Fintype A]
    (π : Matrix (A × (X → Y)) (A × (X → Y)) ℂ) :
    ((MatrixMap.conj (compressAll X Y * basisMatrix Database.ofFun)).amplifyLeft A π).trace =
      ∑ H : X → Y, ((MatrixMap.conj (evalRow H)).amplifyLeft A π).trace := by
  classical
  rw [sum_trace_amplifyLeft_conj_evalRow, MatrixMap.amplifyLeft_conj, MatrixMap.conj_apply,
    trace_mul_cycle, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
    Matrix.one_mul, conjTranspose_compressAll_mul_basisMatrix_mul_self, one_kronecker_one,
    Matrix.one_mul]

end Quantum
