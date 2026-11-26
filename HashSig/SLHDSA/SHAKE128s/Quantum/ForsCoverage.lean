/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Proof.ForsDisclosureTape
public import VCVio.Quantum.Oracle.ParallelPreimage

/-!
# Quantum digest search with an independent FORS disclosure transcript

The search oracle returns a full digest. The challenger accepts when parsing the digest of the
output address selects disclosed leaves in all fourteen trees. The adversary can depend on the
fixed disclosures. The oracle is uniform independently of them.
-/

@[expose] public section

open Quantum MeasureTheory
open scoped ENNReal

namespace SLHDSA.SHAKE128s.ForsCoverage

universe u v w

variable {Y : Type}

/-- Full oracle responses accepted by the FIPS message-digest parser, including the nine
bits that the parser discards. The equivalence specifies the response-register encoding. -/
noncomputable def coveredAnswers (e : Y ≃ HashOutput) (d : Disclosures) : Finset Y :=
  let split := e.trans (Equiv.ofBijective MessageDigest.split MessageDigest.split_bijective)
  ((Finset.univ.filter (Covered d)) ×ˢ (Finset.univ : Finset (BitVec 2 × BitVec 7))).map
    split.symm.toEmbedding

theorem mem_coveredAnswers (e : Y ≃ HashOutput) (d : Disclosures) (y : Y) :
    y ∈ coveredAnswers e d ↔ Covered d (MessageDigest.parse (e y)) := by
  classical
  unfold coveredAnswers
  rw [Finset.mem_map_equiv]
  simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
  rfl

theorem card_coveredAnswers (e : Y ≃ HashOutput) (d : Disclosures) :
    (coveredAnswers e d).card = (∑ i, ∏ t, (d i t).card) * 512 := by
  simp [coveredAnswers, covered_card, Fintype.card_prod, Fintype.card_bitVec]

/-- The additive response register for byte-string XOR, indexed by the FIPS digest's bits. -/
abbrev DigestBits := Fin 240 → Fin 2

/-- Read the 240 bits in their native least-significant-bit order. -/
def toBits (v : HashOutput) : DigestBits := fun i => if v.getLsbD i.val then 1 else 0

/-- Parsing via `bitsEquiv` retains the entire raw digest. -/
noncomputable def bitsEquiv : HashOutput ≃ DigestBits := Equiv.ofBijective toBits (by
  apply (Fintype.bijective_iff_injective_and_card _).2
  constructor
  · intro u v h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hb := congrFun h ⟨i, hi⟩
    change (if u.getLsbD i then (1 : Fin 2) else 0) = (if v.getLsbD i then 1 else 0) at hb
    cases hu : u.getLsbD i <;> cases hv : v.getLsbD i <;> simp_all
  · norm_num [HashOutput, messageDigestBytes, DigestBits, Fintype.card_fun, Fintype.card_bitVec])

/-- Addition in the coherent response register is bitwise XOR of the complete raw digests. -/
theorem bitsEquiv_xor (u v : HashOutput) : bitsEquiv (u ^^^ v) = bitsEquiv u + bitsEquiv v := by
  funext i
  change toBits (u ^^^ v) i = toBits u i + toBits v i
  simp only [toBits, BitVec.getLsbD_xor]
  cases u.getLsbD i.val <;> cases v.getLsbD i.val <;> decide

variable {X : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
variable [AddCommGroup Y] {L : LocalSig.{u, v}} {W : QReg → Type w} {A : QReg}

/-- The law of the full oracle answer at the address output by the quantum program. -/
noncomputable def digestLaw [MeasurableSpace Y] (I : L.Interp)
    (x : QuantumComp L (qromBatchSpec X Y) W A) (ρ : SubState A) (guess : (Σ B, W B) → X) :
    Measure Y :=
  sampledEvalDistMap parallelOracleRuntime I x ρ fun H leaf => H (guess leaf)

/-- A singleton of the observed digest law is the fixed-target preimage game. -/
theorem digestLaw_singleton [MeasurableSpace Y] [MeasurableSingletonClass Y] (I : L.Interp)
    (x : QuantumComp L (qromBatchSpec X Y) W A) (ρ : SubState A) (guess : (Σ B, W B) → X)
    (y : Y) : digestLaw I x ρ guess {y} = preimageSearchAdvantage y I x ρ guess := by
  rw [digestLaw, sampledEvalDistMap_apply _ _ _ _ _ (MeasurableSet.singleton _),
    preimageSearchAdvantage_eq_sum]
  apply Finset.sum_congr rfl
  intro H _
  congr 1
  simp only [QuantumRuntime.evalDistMap_apply _ _ _ _ _ (MeasurableSet.singleton _)]
  apply tsum_congr
  intro leaf
  simp [Set.indicator_apply]

/-- Search for any full digest in a fixed acceptance set. The events for different
accepted digests are disjoint even when the output address depends on the quantum run. -/
theorem digestLaw_finset_le [MeasurableSpace Y] [MeasurableSingletonClass Y] (I : L.Interp)
    {x : QuantumComp L (qromBatchSpec X Y) W A} (ρ : SubState A) (guess : (Σ B, W B) → X)
    (accepted : Finset Y) {q Q : ℕ} (hq : x.IsTotalQueryBound q) (hQ : x.IsPointBound Q) :
    digestLaw I x ρ guess (accepted : Set Y) ≤
      ENNReal.ofReal ((1 + 2 * Real.sqrt ((q : ℝ) * Q)) ^ 2) *
        ((accepted.card : ℝ≥0∞) / Fintype.card Y) := by
  rw [← sum_measure_singleton]
  calc
    _ ≤ ∑ _y ∈ accepted, ENNReal.ofReal ((1 + 2 * Real.sqrt ((q : ℝ) * Q)) ^ 2) /
          Fintype.card Y := by
      apply Finset.sum_le_sum
      intro y _
      rw [digestLaw_singleton]
      exact (preimageSearchAdvantage_le_of_isPointBound y I hq hQ ρ guess).trans (min_le_right ..)
    _ = _ := by simp [div_eq_mul_inv, mul_comm, mul_assoc]

/-- The standalone FORS bound for independent disclosures. A sequential program can use one
point per round. The nine unparsed bits cancel in the acceptance density. -/
theorem digestLaw_covered_le [MeasurableSpace Y] [MeasurableSingletonClass Y] (I : L.Interp)
    (e : Y ≃ HashOutput) (d : Disclosures) {x : QuantumComp L (qromBatchSpec X Y) W A}
    (ρ : SubState A) (guess : (Σ B, W B) → X) {q : ℕ}
    (hr : x.IsTotalQueryBound q) (hp : x.IsPointBound q) :
    digestLaw I x ρ guess (coveredAnswers e d : Set Y) ≤
      ENNReal.ofReal ((1 + 2 * (q : ℝ)) ^ 2) *
        ((∑ i, ∏ t, (d i t).card : ℕ) / (2 ^ 231 : ℝ≥0∞)) := by
  have h := digestLaw_finset_le I ρ guess (coveredAnswers e d) hr hp
  have hc : Fintype.card Y = 2 ^ 240 := by
    rw [Fintype.card_congr e]
    exact Fintype.card_bitVec _
  rw [Real.sqrt_mul_self (by positivity), card_coveredAnswers, hc] at h
  convert h using 2
  push_cast
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
  congr 1
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_inv]

/-- Independent 128-bit challenge randomizers and independent parsed signing digests. -/
abbrev Challenges (p : ℕ) := Fin p → BitVec 128 × View

/-- Run the search after the full independent challenge transcript has been disclosed. The
output address must be fresh according to the challenger. Both the program and its state
may depend on the transcript, while the search oracle is sampled independently inside the run. -/
noncomputable def freshSearch (p : ℕ) (I : L.Interp) (e : Y ≃ HashOutput)
    (x : Challenges p → QuantumComp L (qromBatchSpec X Y) W A)
    (ρ : Challenges p → SubState A) (guess : Challenges p → (Σ B, W B) → X)
    (fresh : Challenges p → X → Prop) : ℝ≥0∞ :=
  ∑ t : Challenges p, (Fintype.card (Challenges p) : ℝ≥0∞)⁻¹ *
    (sampledEvalDistMap parallelOracleRuntime I (x t) (ρ t) fun H l =>
      fresh t (guess t l) ∧ Covered (ForsDisclosureTape.disclosures (fun j => (t j).2))
        (MessageDigest.parse (e (H (guess t l))))) {True}

/-- The expected coverage probability of a uniform target after the independent disclosure tape. -/
noncomputable def meanCoverage (p : ℕ) : ℝ≥0∞ :=
  ∑ t : Challenges p, (Fintype.card (Challenges p) : ℝ≥0∞)⁻¹ *
    ((∑ i, ∏ j, (ForsDisclosureTape.disclosures (fun r => (t r).2) i j).card : ℕ) /
      (2 ^ 231 : ℝ≥0∞))

/-- Without signing disclosures there is no covered target. -/
theorem meanCoverage_zero : meanCoverage 0 = 0 := by
  classical
  simp [meanCoverage, ForsDisclosureTape.disclosures, Tree, forsTrees]

/-- One disclosed signature covers precisely one parsed target. -/
theorem meanCoverage_one : meanCoverage 1 = (2 ^ 231 : ℝ≥0∞)⁻¹ := by
  classical
  have hcard (t : Challenges 1) (i : Instance) (j : Tree) :
      (ForsDisclosureTape.disclosures (fun r => (t r).2) i j).card =
        if i = (t 0).2.1 then 1 else 0 := by
    by_cases h : i = (t 0).2.1
    · subst i
      simp [ForsDisclosureTape.disclosures, Finset.univ_unique, Finset.filter_singleton]
    · simp [ForsDisclosureTape.disclosures, Finset.univ_unique, Ne.symm h, h]
  have hsum (t : Challenges 1) : (∑ i, ∏ j,
      (ForsDisclosureTape.disclosures (fun r => (t r).2) i j).card) = 1 := by
    simp_rw [hcard, Finset.prod_const, Finset.card_univ]
    simp [Tree, forsTrees]
  have hn : (Fintype.card (Challenges 1) : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold meanCoverage
  simp only [hsum, Nat.cast_one, one_div, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← mul_assoc, ENNReal.mul_inv_cancel hn (ENNReal.natCast_ne_top _), one_mul]

/-- Search for a fresh address whose digest is covered by an independent signing tape costs
the mean coverage density times the quantum search factor. -/
theorem freshSearch_le (p q : ℕ) (I : L.Interp) (e : Y ≃ HashOutput)
    (x : Challenges p → QuantumComp L (qromBatchSpec X Y) W A)
    (ρ : Challenges p → SubState A) (guess : Challenges p → (Σ B, W B) → X)
    (fresh : Challenges p → X → Prop) (hr : ∀ t, (x t).IsTotalQueryBound q)
    (hp : ∀ t, (x t).IsPointBound q) :
    freshSearch p I e x ρ guess fresh ≤
      ENNReal.ofReal ((1 + 2 * (q : ℝ)) ^ 2) * meanCoverage p := by
  classical
  let : MeasurableSpace Y := ⊤
  unfold freshSearch meanCoverage
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t _
  rw [mul_left_comm]
  apply mul_le_mul le_rfl _ bot_le bot_le
  let d := ForsDisclosureTape.disclosures (fun j => (t j).2)
  apply le_trans _ (digestLaw_covered_le I e d (ρ t) (guess t) (hr t) (hp t))
  rw [digestLaw, sampledEvalDistMap_apply _ _ _ _ _ (MeasurableSet.singleton _),
    sampledEvalDistMap_apply _ _ _ _ _ MeasurableSet.of_discrete]
  apply Finset.sum_le_sum
  intro H _
  apply mul_le_mul le_rfl _ bot_le bot_le
  simp only [QuantumRuntime.evalDistMap_apply _ _ _ _ _ (MeasurableSet.singleton _),
    QuantumRuntime.evalDistMap_apply _ _ _ _ _ MeasurableSet.of_discrete]
  apply tsum_le_tsum
  intro leaf
  apply mul_le_mul le_rfl _ bot_le bot_le
  have hd : d = ForsDisclosureTape.disclosures (fun j => (t j).2) := rfl
  by_cases h : Covered d (MessageDigest.parse (e (H (guess t leaf))))
  · by_cases hf : fresh t (guess t leaf) <;>
      simp [mem_coveredAnswers, ← hd, h, hf]
  · simp [mem_coveredAnswers, ← hd, h]

end SLHDSA.SHAKE128s.ForsCoverage
