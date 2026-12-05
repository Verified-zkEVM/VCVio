/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Scores.SigningState
public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Run.LoadGuard
public import VCVio.Quantum.Oracle.Compressed.TotalTable
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Scores.SigningState
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Scores.UnionQuery
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Scores.UnionRead
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Scores.Adaptive
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.Calls

/-!
# The terminal fresh covered-digest read

The final basis read charges the joint candidate score and the backward mean.
Total-table support excludes a blank answer after decompression, including for
subnormalized mixed states.
-/

public section

open Quantum Matrix MeasureTheory
open scoped Kronecker BigOperators MatrixOrder ComplexOrder ENNReal

namespace SLHDSA.SHAKE128s.AdaptiveFors

open ForsCoverage
variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
variable {W : QReg}

omit [AddCommGroup Y] in
private theorem compressAt_restoreAt (x : X) (t s : Rest (Y := Y) x) (u v : Option Y) :
    compressAt Y x (restoreAt x t u) (restoreAt x s v) =
      if t = s then cellCompress Y u v else 0 := by
  classical
  have cell (t : Rest (Y := Y) x) (u : Option Y) : restoreAt x t u x = u := by
    simp [restoreAt, Equiv.funSplitAt_symm_apply]
  have away : (∀ j ≠ x, restoreAt x t u j = restoreAt x s v j) ↔ t = s := by
    constructor
    · intro h
      funext j
      simpa [restoreAt, Equiv.funSplitAt_symm_apply, j.property] using h j j.property
    · rintro rfl j hj
      simp [restoreAt, Equiv.funSplitAt_symm_apply, hj]
  rw [compressAt_apply]
  simp only [cell, away]

omit [AddCommGroup Y] in
private theorem fibre_compressAt (x : X) (v : W × Database X Y → ℂ)
    (e : W) (t : Rest (Y := Y) x) (u : Option Y) :
    (((1 : Matrix W W ℂ) ⊗ₖ compressAt Y x) *ᵥ v) (e, restoreAt x t u) =
      (cellCompress Y *ᵥ fibre (Function.curry v) e x t) u := by
  classical
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kronecker_apply, Matrix.one_apply,
    ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single e (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
  simp only [ite_true]
  rw [← (Equiv.funSplitAt x (Option Y)).symm.sum_comp (fun db =>
    compressAt Y x (restoreAt x t u) db * v (e, db)), Fintype.sum_prod_type]
  have block (v : Option Y) (s : Rest (Y := Y) x) :
      compressAt Y x (restoreAt x t u) (restoreAt x s v) =
        if t = s then cellCompress Y u v else 0 := compressAt_restoreAt x t s u v
  change (∑ v' : Option Y, ∑ s : Rest (Y := Y) x,
    compressAt Y x (restoreAt x t u) (restoreAt x s v') * v (e, restoreAt x s v')) = _
  simp only [block, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rfl

private theorem decomposed_valid {I : Type} [Fintype I] (x : X)
    (ket : I → W × Database X Y → ℂ)
    {ρ : Matrix (W × Database X Y) (W × Database X Y) ℂ}
    (decompose : ρ = ∑ i, outer (ket i)) (total : CompressedTotalTable ρ)
    (i : I) (e : W) (t : Rest (Y := Y) x) :
    validReadCell (fibre (Function.curry (ket i)) e x t) := by
  classical
  let K := (1 : Matrix W W ℂ) ⊗ₖ compressAt Y x
  let a := (e, restoreAt x t (none : Option Y))
  have zero : MatrixMap.conj K ρ a a = 0 := by
    by_contra hn
    have h := total.decompressAt x
    rw [MatrixMap.amplifyLeft_conj] at h
    have support := (h _ _ hn).1
    exact support (by simp [a, restoreAt, Equiv.funSplitAt_symm_apply])
  have weights :
      (MatrixMap.conj K ρ a a).re = ∑ i, ‖(K *ᵥ ket i) a‖ ^ 2 := by
    rw [decompose, map_sum]
    simp only [Matrix.sum_apply, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [MatrixMap.conj_apply, outer, mul_vecMulVec, vecMulVec_mul, ← star_mulVec]
    rw [vecMulVec_apply, Pi.star_apply, Complex.star_def, Complex.mul_conj,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [zero, Complex.zero_re] at weights
  have hle : ‖(K *ᵥ ket i) a‖ ^ 2 ≤ ∑ j, ‖(K *ᵥ ket j) a‖ ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg ‖(K *ᵥ ket j) a‖) (Finset.mem_univ i)
  rw [← weights] at hle
  have hk : (K *ᵥ ket i) a = 0 := by
    have hn := norm_nonneg ((K *ᵥ ket i) a)
    rw [← norm_eq_zero]
    nlinarith
  unfold validReadCell
  rw [← fibre_compressAt]
  exact hk

/-- The total answer mass of a set under an actual fixed-address basis read. -/
noncomputable def terminalWeight (s : Finset Y) (x : X)
    (ρ : Matrix (W × Database X Y) (W × Database X Y) ℂ) : ℝ :=
  freshReadWeight (fun _ : Unit => x) (fun _ y _ => if y ∈ s then 1 else 0) ρ

private theorem terminalWeight_nonneg (s : Finset Y) (x : X)
    {ρ : Matrix (W × Database X Y) (W × Database X Y) ℂ} (positive : ρ.PosSemidef) :
    0 ≤ terminalWeight s x ρ := by
  let J := (compressedRuntime X Y).run₂ .instruments
    (QComp.callBasis () W (x, (0 : Y)) (fun p _ => p.2))
  unfold terminalWeight freshReadWeight
  apply Finset.expect_nonneg
  intro r _
  apply Finset.sum_nonneg
  intro y _
  change 0 ≤ databaseWeight (fun _ => if y ∈ s then 1 else 0) (J.branch y ρ)
  exact databaseWeight_nonneg _ (fun _ => by split_ifs <;> norm_num)
    (J.posSemidef_branch_apply y positive)

private theorem terminalWeight_outer (s : Finset Y) (x : X) (v : W × Database X Y → ℂ) :
    terminalWeight s x (outer v) =
      ∑ e : W, ∑ t : Rest (Y := Y) x,
        readMass 0 s (fibre (Function.curry v) e x t) := by
  rw [terminalWeight, readWeight_outer]
  simp only [Finset.expect_eq_sum_div_card, Finset.univ_unique, Finset.sum_singleton,
    Finset.card_singleton, Nat.cast_one, div_one, readMass]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro t _
  have filtered : Finset.univ.filter (fun y : Y => y ∈ s) = s := by ext y; simp
  conv_rhs => rw [← filtered, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hy : y ∈ s <;> simp [hy]

private theorem terminalWeight_outer_le {κ : ℝ} (hκ : κ ∈ Set.Icc 0 1) (parse : Y → View)
    (τ : ℝ) (n : ℕ)
    (d : Disclosures) (eligible : Finset X) (x : X) (fresh : x ∈ eligible)
    (v : W × Database X Y → ℂ)
    (valid : ∀ e t, validReadCell (fibre (Function.curry v) e x t)) :
    √(terminalWeight (Finset.univ.filter fun y => Covered d (parse y)) x (outer v)) ≤
      √(databaseWeight (kappaDatabaseScore κ parse τ n d eligible) (outer v)) +
        √(meanCandidatePotential parse n d * (outer v).trace.re) := by
  classical
  let s := Finset.univ.filter fun y => Covered d (parse y)
  let score := kappaDatabaseScore κ parse τ n d eligible
  let mean := meanCandidatePotential parse n d
  let p (e : W × Rest (Y := Y) x) :=
    readMass 0 s (fibre (Function.curry v) e.1 x e.2)
  let q (e : W × Rest (Y := Y) x) :=
    ∑ u, score (restoreAt x e.2 u) * ‖fibre (Function.curry v) e.1 x e.2 u‖ ^ 2
  let charge (e : W × Rest (Y := Y) x) :=
    mean * ‖fibre (Function.curry v) e.1 x e.2 none‖ ^ 2
  have hmean : 0 ≤ mean := Finset.expect_nonneg
    (fun y _ => (completionPotential_mem_Icc parse (parse y) n d).1)
  have hscore (db : Database X Y) : 0 ≤ score db := (kappaDatabaseScore_mem_Icc hκ ..).1
  have cell (e : W × Rest (Y := Y) x) : √(p e) ≤ √(q e) + √(charge e) := by
    have h := unionKappaScore_terminal_read_mean_le hκ parse τ n d eligible
      (restoreAt x e.2 none) x fresh 0 _ (valid e.1 e.2)
    simpa only [p, q, charge, mean, score, s, kappaDatabaseScore, restoreAt_update] using h
  have root := sqrt_sum_le p q charge
    (fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (fun _ => Finset.sum_nonneg fun _ _ => mul_nonneg (hscore _) (sq_nonneg _))
    (fun _ => mul_nonneg hmean (sq_nonneg _)) cell
  have qsum : (∑ e, q e) = databaseWeight score (outer v) := by
    rw [weight_outer, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun e _ =>
      fibre_sum_prior (fun _ : Unit => x) score v () e
  have tsum : (∑ e, charge e) ≤ mean * (outer v).trace.re := by
    have trace : (outer v).trace.re = ∑ e : W, ∑ db, ‖v (e, db)‖ ^ 2 := by
      simpa only [databaseWeight_const, one_mul] using
        (weight_outer (W := W) (fun _ : Database X Y => 1) v)
    rw [Fintype.sum_prod_type, trace]
    simp only [charge, ← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ hmean
    refine Finset.sum_le_sum fun e _ => ?_
    have eq := fibre_sum_prior (fun _ : Unit => x) (fun _ => 1) v () e
    simp only [one_mul] at eq
    rw [← eq]
    exact Finset.sum_le_sum fun t _ =>
      Finset.single_le_sum (fun u _ => sq_nonneg ‖fibre (Function.curry v) e x t u‖)
        (Finset.mem_univ none)
  rw [terminalWeight_outer]
  rw [qsum] at root
  have h := root.trans (add_le_add_right (Real.sqrt_le_sqrt tsum) _)
  simpa only [Fintype.sum_prod_type, p] using h

private theorem ofReal_rpow_half (r : ℝ) (hr : 0 ≤ r) :
    (ENNReal.ofReal r) ^ (2⁻¹ : ℝ) = ENNReal.ofReal √r := by
  rw [ENNReal.ofReal_rpow_of_nonneg hr (by norm_num), Real.sqrt_eq_rpow, one_div]

/-- A terminal read of an eligible address charges the root of the mixed joint
candidate `κ`-score plus the root of the backward mean times incoming trace. -/
theorem rpow_inv_two_kappaTerminalWeight_le {κ : ℝ} (hκ : κ ∈ Set.Icc 0 1) (parse : Y → View)
    (τ : ℝ) (n : ℕ)
    (d : Disclosures) (eligible : Finset X) (x : X) (fresh : x ∈ eligible)
    {ρ : Matrix (W × Database X Y) (W × Database X Y) ℂ}
    (positive : ρ.PosSemidef) (total : CompressedTotalTable ρ) :
    (ENNReal.ofReal (terminalWeight (W := W) (Finset.univ.filter fun y => Covered d (parse y))
      x ρ)) ^ (2⁻¹ : ℝ) ≤
      (ENNReal.ofReal (databaseWeight (W := W) (kappaDatabaseScore κ parse τ n d eligible)
        ρ)) ^ (2⁻¹ : ℝ) +
      (ENNReal.ofReal (meanCandidatePotential parse n d * ρ.trace.re)) ^ (2⁻¹ : ℝ) := by
  classical
  obtain ⟨T, hT⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp positive.nonneg
  let ket (j i : W × Database X Y) := star (T j i)
  have decompose : ρ = ∑ j, outer (ket j) := by
    ext a b
    rw [hT]
    simp [outer, ket, Matrix.mul_apply, Matrix.star_eq_conjTranspose, vecMulVec_apply,
      Pi.star_apply]
  let s := Finset.univ.filter fun y => Covered d (parse y)
  let score := kappaDatabaseScore κ parse τ n d eligible
  let mean := meanCandidatePotential parse n d
  have hmean : 0 ≤ mean := Finset.expect_nonneg
    (fun y _ => (completionPotential_mem_Icc parse (parse y) n d).1)
  have hscore (db : Database X Y) : 0 ≤ score db := (kappaDatabaseScore_mem_Icc hκ ..).1
  have pos (i : W × Database X Y) : (outer (ket i)).PosSemidef :=
    Matrix.posSemidef_vecMulVec_self_star _
  have hread : ENNReal.ofReal (terminalWeight s x ρ) =
      ∑' i, ENNReal.ofReal (terminalWeight s x (outer (ket i))) := by
    rw [decompose, terminalWeight, readWeight_sum, tsum_fintype]
    exact ENNReal.ofReal_sum_of_nonneg (fun i _ => terminalWeight_nonneg s x (pos i))
  have hprior : ENNReal.ofReal (databaseWeight score ρ) =
      ∑' i, ENNReal.ofReal (databaseWeight score (outer (ket i))) := by
    rw [decompose, weight_sum, tsum_fintype, ENNReal.ofReal_sum_of_nonneg]
    exact fun i _ => databaseWeight_nonneg score hscore (pos i)
  have hcharge : ENNReal.ofReal (mean * ρ.trace.re) =
      ∑' i, ENNReal.ofReal (mean * (outer (ket i)).trace.re) := by
    simp_rw [← databaseWeight_const mean]
    rw [decompose, weight_sum, tsum_fintype, ENNReal.ofReal_sum_of_nonneg]
    exact fun i _ => databaseWeight_nonneg _ (fun _ => hmean) (pos i)
  change (ENNReal.ofReal (terminalWeight s x ρ)) ^ (2⁻¹ : ℝ) ≤
    (ENNReal.ofReal (databaseWeight score ρ)) ^ (2⁻¹ : ℝ) +
      (ENNReal.ofReal (mean * ρ.trace.re)) ^ (2⁻¹ : ℝ)
  rw [hread, hprior, hcharge]
  apply rpow_inv_two_tsum_le_of_le_add
  intro i
  have h := terminalWeight_outer_le hκ parse τ n d eligible x fresh (ket i)
    (decomposed_valid x ket decompose total i)
  rw [ofReal_rpow_half _ (terminalWeight_nonneg s x (pos i)),
    ofReal_rpow_half _ (databaseWeight_nonneg score hscore (pos i)),
    ofReal_rpow_half _ (mul_nonneg hmean (pos i).trace_re_nonneg),
    ← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
  exact ENNReal.ofReal_le_ofReal h

/-- A terminal read of an eligible address charges the root of the mixed joint
candidate score plus the root of the backward mean times incoming trace. -/
theorem rpow_inv_two_terminalWeight_le (parse : Y → View) (τ : ℝ) (n : ℕ)
    (d : Disclosures) (eligible : Finset X) (x : X) (fresh : x ∈ eligible)
    {ρ : Matrix (W × Database X Y) (W × Database X Y) ℂ}
    (positive : ρ.PosSemidef) (total : CompressedTotalTable ρ) :
    (ENNReal.ofReal (terminalWeight (W := W) (Finset.univ.filter fun y => Covered d (parse y))
      x ρ)) ^ (2⁻¹ : ℝ) ≤
      (ENNReal.ofReal (databaseWeight (W := W) (databaseScore parse τ n d eligible)
        ρ)) ^ (2⁻¹ : ℝ) +
      (ENNReal.ofReal (meanCandidatePotential parse n d * ρ.trace.re)) ^ (2⁻¹ : ℝ) := by
  have h := rpow_inv_two_kappaTerminalWeight_le ⟨zero_le_one, le_rfl⟩ parse τ n d eligible x
    fresh positive total
  simp only [kappaDatabaseScore_one] at h
  exact h

end SLHDSA.SHAKE128s.AdaptiveFors

namespace SLHDSA.SHAKE128s.CanonicalOverlay

open AdaptiveFors ForsCoverage

variable {D : Finset Bytes} {W : QReg}

private theorem coverageRead_outcomeMeasure_true (x : D) (test : HashOutput → Bool)
    (ρ : SubState (W × Database D DigestBits)) :
    ((compressedRuntime D DigestBits).run₂ .instruments
        (coverageRead D W x.val test)).outcomeMeasure ρ {true} =
      ENNReal.ofReal (terminalWeight (W := W)
        (Finset.univ.filter fun y => test (bitsEquiv.symm y) = true) x ρ.matrix) := by
  classical
  let J := (compressedRuntime D DigestBits).run₂ .instruments
    (QComp.callBasis () W (x, 0) (fun p _ => p.2))
  simp only [DSubInstrument.outcomeMeasure_apply_singleton, coverageRead, dite_eq_left x.property,
    QuantumRuntime.run₂_bind, QuantumRuntime.run₂_pure, SubInstrument.bind,
    DSubInstrument.branch_bind_apply, tsum_fintype, Matrix.trace_sum, Complex.re_sum]
  apply congrArg ENNReal.ofReal
  simp only [terminalWeight, freshReadWeight, Finset.expect_eq_sum_div_card, Finset.univ_unique,
    Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, div_one, databaseWeight_const,
    Finset.mem_filter, Finset.mem_univ, true_and]
  apply Finset.sum_congr rfl
  intro y _
  change ((SubInstrument.pure (test (bitsEquiv.symm y))).branch true
    (J.branch y ρ.matrix)).trace.re = _
  by_cases hit : test (bitsEquiv.symm y) = true
  · simp [hit, J]
  · rw [SubInstrument.branch_pure_of_ne (Ne.symm hit), LinearMap.zero_apply,
      Matrix.trace_zero, Complex.zero_re, ite_eq_right hit, zero_mul]

/-- The actual terminal call at a valid, parsed signature charges the mixed candidate
`κ`-score and backward mean. A logged digest address has zero terminal payoff. -/
theorem rpow_inv_two_kappaTerminalCoverageCall_le {κ : ℝ} (hκ : κ ∈ Set.Icc 0 1) (setup : Setup)
    (memo : Bytes → Digest) (served : List HashOutput) (forge : Game.Forgery)
    (log : Game.SigningLog) (eligible : Finset D) (τ : ℝ) (n : ℕ)
    (ρ : SubState (W × Database D DigestBits)) (total : CompressedTotalTable ρ.matrix)
    (inside : ∀ f sig, forge.message.frame = some f →
      Signature.fromBytes? forge.signature = some sig →
      Hashing.messageInput sig.randomizer setup.pk f ∈ D)
    (fresh : ∀ f sig (hf : forge.message.frame = some f)
      (hs : Signature.fromBytes? forge.signature = some sig),
      ¬ LoggedDigestAddress setup.pk memo log (Hashing.messageInput sig.randomizer setup.pk f) →
      (⟨_, inside f sig hf hs⟩ : D) ∈ eligible) :
    (((compressedRuntime D DigestBits).run₂ .instruments
      (terminalCoverageCall D W setup memo served forge log)).outcomeMeasure ρ {true}) ^
      (2⁻¹ : ℝ) ≤
      (ENNReal.ofReal (databaseWeight (W := W)
        (kappaDatabaseScore κ (MessageDigest.parse ∘ bitsEquiv.symm) τ n
          (servedDisclosures served) eligible) ρ.matrix)) ^ (2⁻¹ : ℝ) +
      (ENNReal.ofReal (meanCandidatePotential (MessageDigest.parse ∘ bitsEquiv.symm) n
        (servedDisclosures served) * ρ.matrix.trace.re)) ^ (2⁻¹ : ℝ) := by
  classical
  cases hf : forge.message.frame with
  | none =>
    simp [terminalCoverageCall, hf, QuantumRuntime.run₂_pure]
  | some f =>
    cases hs : Signature.fromBytes? forge.signature with
    | none =>
      simp [terminalCoverageCall, hf, hs, QuantumRuntime.run₂_pure]
    | some sig =>
      let x : D := ⟨Hashing.messageInput sig.randomizer setup.pk f, inside f sig hf hs⟩
      simp only [terminalCoverageCall, hf, hs]
      rw [coverageRead_outcomeMeasure_true x]
      by_cases old : LoggedDigestAddress setup.pk memo log x.val
      · have empty :
            (Finset.univ.filter fun y : DigestBits =>
              decide (FreshCoveredDigest setup (fun _ => bitsEquiv.symm y) memo served forge log)
                = true) = ∅ := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
            Finset.notMem_empty, iff_false]
          rintro ⟨f', s', h'f, h's, h⟩
          obtain rfl : f' = f := Option.some.inj (h'f.symm.trans hf)
          obtain rfl : s' = sig := Option.some.inj (h's.symm.trans hs)
          exact h.1 old
        rw [empty]
        simp [terminalWeight, freshReadWeight, databaseWeight_const]
      · have accepted :
            (Finset.univ.filter fun y : DigestBits =>
              decide (FreshCoveredDigest setup (fun _ => bitsEquiv.symm y) memo served forge log)
                = true) =
              Finset.univ.filter fun y =>
                Covered (servedDisclosures served) (MessageDigest.parse (bitsEquiv.symm y)) := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
          rw [covered_servedDisclosures_iff_disclosed]
          constructor
          · rintro ⟨f', s', h'f, h's, h⟩
            exact h.2
          · exact fun h => ⟨f, sig, hf, hs, old, h⟩
        rw [accepted]
        exact rpow_inv_two_kappaTerminalWeight_le hκ (MessageDigest.parse ∘ bitsEquiv.symm) τ n
          (servedDisclosures served) eligible x (fresh f sig hf hs old) ρ.posSemidef total

/-- The actual terminal call at a valid, parsed signature charges the mixed candidate
score and backward mean. A logged digest address has zero terminal payoff. -/
theorem rpow_inv_two_terminalCoverageCall_le (setup : Setup)
    (memo : Bytes → Digest) (served : List HashOutput) (forge : Game.Forgery)
    (log : Game.SigningLog) (eligible : Finset D) (τ : ℝ) (n : ℕ)
    (ρ : SubState (W × Database D DigestBits)) (total : CompressedTotalTable ρ.matrix)
    (inside : ∀ f sig, forge.message.frame = some f →
      Signature.fromBytes? forge.signature = some sig →
      Hashing.messageInput sig.randomizer setup.pk f ∈ D)
    (fresh : ∀ f sig (hf : forge.message.frame = some f)
      (hs : Signature.fromBytes? forge.signature = some sig),
      ¬ LoggedDigestAddress setup.pk memo log (Hashing.messageInput sig.randomizer setup.pk f) →
      (⟨_, inside f sig hf hs⟩ : D) ∈ eligible) :
    (((compressedRuntime D DigestBits).run₂ .instruments
      (terminalCoverageCall D W setup memo served forge log)).outcomeMeasure ρ {true}) ^
      (2⁻¹ : ℝ) ≤
      (ENNReal.ofReal (databaseWeight (W := W)
        (databaseScore (MessageDigest.parse ∘ bitsEquiv.symm) τ n
          (servedDisclosures served) eligible) ρ.matrix)) ^ (2⁻¹ : ℝ) +
      (ENNReal.ofReal (meanCandidatePotential (MessageDigest.parse ∘ bitsEquiv.symm) n
        (servedDisclosures served) * ρ.matrix.trace.re)) ^ (2⁻¹ : ℝ) := by
  have h := rpow_inv_two_kappaTerminalCoverageCall_le ⟨zero_le_one, le_rfl⟩ setup memo served
    forge log eligible τ n ρ total inside fresh
  simp only [kappaDatabaseScore_one] at h
  exact h

end SLHDSA.SHAKE128s.CanonicalOverlay
