/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.ProjectionMean

/-!
# Hidden graph guesses in a coherent SHAKE-128s batch

The locator reads a lane of the basis state. On a fixed public-key fibre a
redraw at an unavailable coordinate preserves the entire substate. Summing
the individual lane estimates bounds the union without independence.
-/

public section
open ProbabilityTheory.UniformTable
open Quantum Matrix
open scoped ENNReal ComplexOrder BigOperators
namespace SLHDSA.SHAKE128s.CanonicalOverlay.Wire
open QuantumRuntime SLHDSA.SHAKE128s.CanonicalGraph ForsCoverage

variable {B k : ℕ} {E : QReg} {W : Type} [Fintype W] [DecidableEq W]
local notation "Reg" => ((Fin k → QuantumGame.Address B × DigestBits) × E)

/-- At least one lane guesses the value of an unopened graph cell. -/
@[expose] def hiddenBatch (setup : Setup) (h : List HashOutput) (j : Reg) : Prop :=
  ∃ i, UnopenedMatch (opened setup h) setup.table.1
    (locateGuess setup.publicSeed (j.1 i).1.bytes)

/-- If no lane guesses an unavailable graph label, the routed reference and the full graph agree
on every lane of the batch. -/
theorem batch_agree (setup : Setup) (h : List HashOutput) (j : Reg)
    (miss : ¬ hiddenBatch (E := E) setup h j) (base : Bytes → HashOutput) (i : Fin k) :
    reference setup h base (j.1 i).1.bytes = full setup base (j.1 i).1.bytes :=
  by_contra fun ne => miss ⟨i, unopenedMatch_of_reference_ne_full setup h base _ ne⟩

variable (prf seed : Digest) (padding : Padding)
local notation "env" => (fun x : Cells => Setup.mk prf seed (x, padding))

open Classical in
/-- The hidden-row weight on any redraw-stable fibre costs one inverse
digest cardinality per lane against the incoming trace. -/
theorem sum_hiddenBatch_le (s : Finset Cells) (h : List HashOutput)
    (stable : ∀ x i v, ¬ available (env x) h i → (Function.update x i v ∈ s ↔ x ∈ s))
    (ρ : Cells → SubState (Reg × W))
    (same : ∀ x i v, ¬ available (env x) h i → ρ (Function.update x i v) = ρ x) :
    ∑ x ∈ s, rowWeight (hiddenBatch (B := B) (k := k) (E := E) (env x) h) (ρ x).matrix ≤
      ∑ x ∈ s, (1 / 2 ^ 128 * (k * ENNReal.ofReal (ρ x).matrix.trace.re)) := by
  classical
  let w (x : Cells) (j : Reg × W) := ((ρ x).matrix j j).re
  have pos (x j) : 0 ≤ w x j :=
    (Complex.nonneg_iff.mp ((ρ x).posSemidef.diag_nonneg (i := j))).1
  let guess (i : Fin k) (j : Reg × W) := locateGuess seed (j.1.1 i).1.bytes
  let hit (x : Cells) i j := UnopenedMatch (opened (env x) h) x (guess i j)
  have lane (i : Fin k) :
      ∑ x ∈ s, ∑ j, (if hit x i j then w x j else 0) ≤
        (∑ x ∈ s, (ρ x).matrix.trace.re) / Fintype.card Digest := by
    have b := expect_unopenedMatch_le_of_mask
      (fun x (_ : Unit) => opened (env x) h) (guess i)
      (fun x _ j => if x ∈ s then w x j else 0)
      (fun x _ j => by split <;> [exact pos x j; exact le_rfl])
      (fun x _ j a _ _ ha t off => by
        let v := t a
        rw [show t = Function.update x a v from Function.eq_update_iff.mpr ⟨rfl, off⟩]
        have hn : ¬ available (env x) h a := fun hv => ha ((mem_opened ..).2 hv)
        simp only [stable x a v hn, w, same x a v hn])
    have swap (x j) :
        (if hit x i j then (if x ∈ s then w x j else 0) else 0) =
          if x ∈ s then (if hit x i j then w x j else 0) else 0 := by split_ifs <;> rfl
    simp only [Fintype.sum_unique, Fintype.expect_eq_sum_div_card, ← show
      ∀ x j, hit x i j = UnopenedMatch (opened (env x) h) x (guess i j) from
        fun _ _ => rfl, swap, ← Finset.ite_sum_zero, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter] at b
    rw [div_right_comm, div_le_div_iff_of_pos_right (by positivity)] at b
    simpa only [← Finset.sum_filter, w, Matrix.trace, diag_apply, Complex.re_sum] using b
  let loss (x : Cells) (j : Reg × W) :=
    if hiddenBatch (E := E) (env x) h j.1 then w x j else 0
  have le (x j) : loss x j ≤ ∑ i, if hit x i j then w x j else 0 := by
    have nn (i) (_ : i ∈ Finset.univ) : 0 ≤ if hit x i j then w x j else 0 :=
      ite_nonneg (pos x j) le_rfl
    unfold loss
    split
    · next yes =>
      obtain ⟨i, hi⟩ := yes
      exact le_trans (le_of_eq (ite_eq_left (show hit x i j from hi)).symm)
        (Finset.single_le_sum nn (Finset.mem_univ i))
    · exact Finset.sum_nonneg nn
  have b := Finset.sum_le_sum (s := Finset.univ) fun i _ => lane i
  rw [Finset.sum_comm] at b
  have bound : ∑ x ∈ s, ∑ j, loss x j ≤
      ∑ x ∈ s, (1 / (2:ℝ)^128 * (k * (ρ x).matrix.trace.re)) := by
    refine le_trans (Finset.sum_le_sum fun x _ => ?_) (b.trans_eq ?_)
    · rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun j _ => le x j
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        show Fintype.card Digest = 2 ^ 128 from Fintype.card_bitVec _, Nat.cast_pow,
        Nat.cast_ofNat, ← Finset.mul_sum, ← Finset.mul_sum]
      ring
  have final := ENNReal.ofReal_le_ofReal bound
  rw [ENNReal.ofReal_sum_of_nonneg (fun x _ => Finset.sum_nonneg fun j _ =>
    show 0 ≤ loss x j from ite_nonneg (pos x j) le_rfl),
    ENNReal.ofReal_sum_of_nonneg (fun x _ => by
      have := (ρ x).posSemidef.trace_re_nonneg
      positivity)] at final
  simpa only [rowWeight_eq_sum, loss, w, ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / (2:ℝ)^128),
    ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_natCast,
    ENNReal.ofReal_div_of_pos (by positivity : 0 < (2:ℝ)^128), ENNReal.ofReal_one,
    ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat] using final

end SLHDSA.SHAKE128s.CanonicalOverlay.Wire
