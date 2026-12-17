/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.SliceSplit
import HashSig.SLHDSA.SHAKE128s.Quantum.Memo.JointProjectedCharges

/-!
# Hidden verifier reads on a projected parallel branch

The public root fixes a fibre of graph labels. Extending each diagonal weight
by zero off that fibre lets the unopened-coordinate estimate apply before
summing over decompressed tables.
-/

public section
open Quantum Matrix
open scoped ENNReal Kronecker
namespace SLHDSA.SHAKE128s.CanonicalOverlay.Wire
open QuantumRuntime ForsCoverage SLHDSA.SHAKE128s.CanonicalGraph

variable {A : QReg} {D : Finset Bytes}
local notation "DB" => Database D DigestBits

open Classical in
/-- Structural hits on separated prefixes of the projected experiment. -/
@[expose] noncomputable def projectedTarget (setup : Setup) (D : Finset Bytes) : Terminal D :=
  rowTest fun F y h _ => decide (¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root) ∧
    GoodTargetReadAtAvailable setup (rawBase D F) h y)

open Classical in
/-- The hidden-read allowance is `3824 / 2^128` plus one if the public seed and root satisfy the
exceptional prefix predicate. -/
@[expose] noncomputable def verifierRate (setup : Setup) : ℝ≥0∞ :=
  3824 / 2 ^ 128 + if HashSeparation.Possible (setup.publicSeed, setup.pk.root) then 1 else 0

variable (prf seed : Digest) (padding : Padding)
local notation "env" => (fun x : Cells => Setup.mk prf seed (x, padding))

open Classical in
private theorem weighted_hit (s : Finset Cells) (h : List HashOutput)
    (stable : ∀ x i v, ¬ available (env x) h i → (Function.update x i v ∈ s ↔ x ∈ s))
    (y : Game.Forgery) (base : Bytes → HashOutput) (u : Cells → ℝ)
    (hu : ∀ x, 0 ≤ u x)
    (same : ∀ x i v, ¬ available (env x) h i → u (Function.update x i v) = u x) :
    ∑ x ∈ s, (if VerifierHit base (env x) h y then u x else 0) ≤
      ∑ x ∈ s, (3824 / 2 ^ 128) * u x := by
  let w := fun x => if x ∈ s then u x else 0
  have b := expect_verifierHit_le base prf seed padding h y w
    (fun x => ite_nonneg (hu x) le_rfl) (fun x i v hi => by
      simp only [w, stable x i v hi, same x i v hi])
  rw [Bridge.verifierCap_eq] at b
  norm_num only [Nat.cast_ofNat] at b
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card] at b
  have eq : (∑ x, if VerifierHit base (env x) h y then w x else 0) =
      ∑ x ∈ s, if VerifierHit base (env x) h y then u x else 0 := by
    rw [← Finset.sum_filter_of_ne (s := Finset.univ) (p := fun x => x ∈ s)]
    · simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
      exact Finset.sum_congr rfl fun x hx => by simp [w, hx]
    · intro x _ hx
      by_contra hn
      simp [w, hn] at hx
  rw [eq, show ∑ x, w x = ∑ x ∈ s, u x by simp [w]] at b
  rw [← Finset.mul_sum]
  apply (div_le_div_iff_of_pos_right (show 0 < (Fintype.card Cells : ℝ) by positivity)).mp
  exact b.trans_eq (by ring)

open Classical in
private theorem charge_hit (s : Finset Cells) (h : List HashOutput)
    (stable : ∀ x i v, ¬ available (env x) h i → (Function.update x i v ∈ s ↔ x ∈ s))
    (y : Game.Forgery) (base : Bytes → HashOutput) (u : Cells → ℝ)
    (hu : ∀ x, 0 ≤ u x)
    (same : ∀ x i v, ¬ available (env x) h i → u (Function.update x i v) = u x) :
    ∑ x ∈ s, (if VerifierHit base (env x) h y then ENNReal.ofReal (u x) else 0) ≤
      ∑ x ∈ s, (3824 / 2 ^ 128) * ENNReal.ofReal (u x) := by
  have b := ENNReal.ofReal_le_ofReal (weighted_hit prf seed padding s h stable y base u hu same)
  rw [ENNReal.ofReal_sum_of_nonneg (fun x _ => ite_nonneg (hu x) le_rfl),
    ENNReal.ofReal_sum_of_nonneg (fun x _ => mul_nonneg (by positivity) (hu x))] at b
  simp only [apply_ite ENNReal.ofReal, ENNReal.ofReal_zero,
    ENNReal.ofReal_mul (show (0 : ℝ) ≤ 3824 / 2 ^ 128 by positivity)] at b
  simpa only [ENNReal.ofReal_div_of_pos (by positivity : 0 < (2 : ℝ) ^ 128),
    ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat] using b

open Classical in
private theorem read_sum (event : RowEvent D) (y : Game.Forgery) (c : NonceCache)
    (h : List HashOutput) (log : Game.SigningLog) (ρ : SubState (A × DB)) :
    rowTest event A y c h log ρ.matrix =
      ∑ f, if rowPredicate event y h log f then ENNReal.ofReal (readoutDiag ρ.matrix f)
        else 0 := by
  unfold rowTest
  rw [re_trace_conj_readoutKraus_eq_sum, ENNReal.ofReal_sum_of_nonneg
    (fun f _ => ite_nonneg (readoutDiag_nonneg ρ.posSemidef f) le_rfl)]
  simp only [apply_ite ENNReal.ofReal, ENNReal.ofReal_zero]

open Classical in
/-- On a fixed public fibre, uncovered acceptance costs structural targets
plus one verifier charge on the incoming trace. -/
theorem sum_uncovered_leaf_le (s : Finset Cells) (h : List HashOutput)
    (stable : ∀ x i v, ¬ available (env x) h i → (Function.update x i v ∈ s ↔ x ∈ s))
    (y : Game.Forgery) (c : NonceCache) (log : Game.SigningLog) (ρ : Cells → SubState (A × DB))
    (same : ∀ x i v, ¬ available (env x) h i → ρ (Function.update x i v) = ρ x) :
    ∑ x ∈ s, uncoveredTest (env x) D A y c h log (ρ x).matrix ≤
      ∑ x ∈ s, (projectedTarget (env x) D A y c h log (ρ x).matrix +
        verifierRate (env x) * ENNReal.ofReal (ρ x).matrix.trace.re) := by
  have tr (x : Cells) : ENNReal.ofReal (ρ x).matrix.trace.re =
      ∑ f, ENNReal.ofReal (readoutDiag (ρ x).matrix f) := by
    rw [← sum_readoutDiag, ENNReal.ofReal_sum_of_nonneg
      (fun f _ => readoutDiag_nonneg (ρ x).posSemidef f)]
  simp only [uncoveredTest, projectedTarget, read_sum, tr, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  rw [Finset.sum_comm, Finset.sum_comm (s := s)]
  refine Finset.sum_le_sum fun f _ => ?_
  let u := fun x => readoutDiag (ρ x).matrix f
  have b := charge_hit prf seed padding s h stable y (rawBase D f.lookup) u
    (fun x => readoutDiag_nonneg (ρ x).posSemidef f)
    (fun x i v hi => by unfold u; rw [same x i v hi])
  simp only [verifierRate, add_mul, ← add_assoc, Finset.sum_add_distrib]
  refine le_trans ?_ (add_le_add (add_le_add le_rfl b) le_rfl)
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  simp only [rowPredicate, Bool.and_eq_true, Bool.not_eq_true', jointEvent, decide_eq_true_eq, u]
  split
  · rename_i hit
    rcases hit with ⟨complete, (bad | hidden | target | covered), fresh⟩
    · rw [ite_eq_left bad, one_mul]
      exact le_add_self
    · rw [ite_eq_left hidden]
      exact le_trans le_add_self le_self_add
    · by_cases bad : HashSeparation.Possible (seed, (env x).pk.root)
      · rw [ite_eq_left bad, one_mul]
        exact le_add_self
      rw [ite_eq_left (And.intro complete (And.intro bad target))]
      exact le_trans le_self_add le_self_add
    · exact False.elim (Bool.false_ne_true (fresh.symm.trans (decide_eq_true covered)))
  exact zero_le

end SLHDSA.SHAKE128s.CanonicalOverlay.Wire
