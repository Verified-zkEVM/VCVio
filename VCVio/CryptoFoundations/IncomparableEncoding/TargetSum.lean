/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import VCVio.CryptoFoundations.IncomparableEncoding.NonMaximum
public import VCVio.CryptoFoundations.TweakableHash
public import Mathlib.Algebra.Polynomial.Coeff
public import VCVio.CryptoFoundations.IncomparableEncoding.Error
public import ToMathlib.Data.ENNReal.AbsDiff
public import VCVio.CryptoFoundations.IncomparableEncoding.TargetCollisionReduction

/-!
# Target-sum encoding

The target-sum encoding is Construction 6 of DKKW25.

The file has four parts: the digit-sum code and the encoding; the number of accepted words, the
coefficient `η_T` and the rejection probability of a uniform word; the error bound for an
`ε`-uniform message hash (Lemma 7, `failureMass_le` and `errorAtMost`); and the bridge to the
message hash with the target-collision bound (Lemma 8, `advantage_le_hash`).

## References

- Drake, Khovratovich, Kudinov and Wagner, *Hash-Based Multi-Signatures for Post-Quantum Ethereum*,
  [ePrint 2025/055](https://eprint.iacr.org/2025/055), Construction 6, Lemmas 7 and 8.
-/

public section

/-! ## Target-sum incomparable encoding

The target-sum encoding (Construction 6 of DKKW25) hashes the message and randomizer with a
tweakable hash to get a word of `v` base-`2^w` digits. It returns the word when the digit sum
equals `target`, and fails otherwise. Its code contains every word with digit sum `target`,
whether or not the hash can output it. The code may be empty.

## References

- Drake, Khovratovich, Kudinov and Wagner, *Hash-Based Multi-Signatures for Post-Quantum Ethereum*,
  [ePrint 2025/055](https://eprint.iacr.org/2025/055), Construction 6.
-/

namespace IncomparableEncoding.TargetSum

open IncomparableEncoding

/-- Parameters of the target-sum encoding. The hash bundle contains `seedGen`. The encoding takes
the public seed as an argument and does not require `seedGen` to agree with how a surrounding
scheme samples its public seed. The collision reduction, not correctness, needs the epoch map to be
injective. -/
structure Parameters (PP M R E Tweak : Type) (v w target : ℕ) where
  /-- The tweakable message hash returns exactly `v` base-`2^w` digits. -/
  thf : TweakableHash PP Tweak (M × R) (Codeword v (2 ^ w))
  /-- The public epoch-to-tweak map. -/
  epochToTweak : E → Tweak

variable {PP M R E Tweak : Type} {v w target : ℕ}

/-- The sum of the digits of a word. -/
@[expose] def digitSum {v radix : ℕ} (x : Codeword v radix) : ℕ :=
  ∑ i : Fin v, (x i).val

/-- The target-sum test as a Boolean: the digit sum of `x` equals `target`. -/
@[expose] def accepts (target : ℕ) {v radix : ℕ} (x : Codeword v radix) : Bool :=
  decide (digitSum x = target)

/-- The code of all words with digit sum `target`. -/
@[expose] def code (v w target : ℕ) : Set (Codeword v (2 ^ w)) :=
  {x | digitSum x = target}

/-- Words with the same digit sum are incomparable. -/
theorem incomparableCode_code (v w target : ℕ) :
    IncomparableCode (code v w target) := by
  intro x hx y hy hne
  exact incomparableWords_of_sum_eq hne (hx.trans hy.symm)

/-- The target-sum encoding returns the hash word if its digit sum is `target`, and fails
otherwise. -/
@[expose] def encoding (p : Parameters PP M R E Tweak v w target) :
    IncomparableEncoding PP M R E v (2 ^ w) where
  code := code v w target
  incomparable := incomparableCode_code v w target
  encode pp msg r ep :=
    if digitSum (p.thf.eval pp (p.epochToTweak ep) (msg, r)) = target then
      some (p.thf.eval pp (p.epochToTweak ep) (msg, r))
    else none
  mem_code_of_encode_eq_some := by
    intro pp msg r ep x h
    split at h
    · cases h
      assumption
    · cases h

/-- The encoding returns `x` exactly when the hash outputs `x` and `x` has digit sum `target`. -/
theorem encode_eq_some_iff (p : Parameters PP M R E Tweak v w target)
    (pp : PP) (msg : M) (r : R) (ep : E) (x : Codeword v (2 ^ w)) :
    (encoding p).encode pp msg r ep = some x ↔
      p.thf.eval pp (p.epochToTweak ep) (msg, r) = x ∧ digitSum x = target := by
  simp only [encoding]
  split
  · constructor
    · rintro ⟨⟩
      exact ⟨rfl, ‹_›⟩
    · rintro ⟨rfl, -⟩
      rfl
  · simp only [reduceCtorEq, false_iff, not_and]
    rintro rfl
    assumption

/-- If the target differs from the sum of the maximum digits, every accepted output
has a nonmaximum digit. This includes singleton codes such as target zero. -/
theorem noMaximumOutput_of_target_ne_max (p : Parameters PP M R E Tweak v w target)
    (hne : target ≠ v * (2 ^ w - 1)) : (encoding p).NoMaximumOutput := by
  intro pp msg r ep word hout
  have hsum := ((encode_eq_some_iff p pp msg r ep word).mp hout).2
  by_contra! hmax
  have hall (i : Fin v) : (word i).val = 2 ^ w - 1 := by
    have := (word i).isLt
    have := hmax i
    omega
  apply hne
  rw [← hsum, digitSum]
  simp [hall]

/-- The encoding fails exactly when the hash output's digit sum is not `target`. -/
theorem encode_eq_none_iff (p : Parameters PP M R E Tweak v w target)
    (pp : PP) (msg : M) (r : R) (ep : E) :
    (encoding p).encode pp msg r ep = none ↔
      digitSum (p.thf.eval pp (p.epochToTweak ep) (msg, r)) ≠ target := by
  simp [encoding]

end IncomparableEncoding.TargetSum

/-! ## Target-sum acceptance counts

`acceptedCount v w target` counts the words with digit sum `target`.
`coefficient_eq_acceptedCount` shows that it equals the coefficient `η_T` of `X^target` in
`(1 + X + ⋯ + X^(2^w-1))^v`, the quantity in Lemma 7 of DKKW25. Under the uniform distribution on
words, `uniformEventMass_rejectedWords` gives the rejection probability
`1 - η_T / 2^(wv)`. `acceptedCount_two_le_of_small_target` gives a simple condition for the code
to have at least two words.

## References

- Drake, Khovratovich, Kudinov and Wagner, *Hash-Based Multi-Signatures for Post-Quantum Ethereum*,
  [ePrint 2025/055](https://eprint.iacr.org/2025/055), Construction 6 and Lemma 7.
-/

namespace IncomparableEncoding.TargetSum

open IncomparableEncoding

open ENNReal

/-- The base-`2^w` digit polynomial `1 + X + ⋯ + X^(2^w-1)`. -/
@[expose] noncomputable def digitPolynomial (w : ℕ) : Polynomial ℕ :=
  ∑ d : Fin (2 ^ w), Polynomial.X ^ d.val

/-- The coefficient `η_T` in `(1 + X + ⋯ + X^(2^w-1))^v`. -/
@[expose] noncomputable def coefficient (v w target : ℕ) : ℕ :=
  (digitPolynomial w ^ v).coeff target

/-- The finite set of all target-sum words. -/
@[expose] def acceptedWords (v w target : ℕ) : Finset (Codeword v (2 ^ w)) :=
  Finset.univ.filter fun x => digitSum x = target

/-- The exact finite acceptance count, including empty and impossible codes. -/
@[expose] def acceptedCount (v w target : ℕ) : ℕ :=
  (acceptedWords v w target).card

/-- A parameter-only acceptance count of at least two supplies the generic code premise. -/
theorem exists_two_mem_code_of_two_le_acceptedCount (v w target : ℕ)
    (hcount : 2 ≤ acceptedCount v w target) :
    ∃ x y : Codeword v (2 ^ w),
      x ∈ code v w target ∧ y ∈ code v w target ∧ x ≠ y := by
  have hcard : 1 < (acceptedWords v w target).card := by
    dsimp only [acceptedCount] at hcount
    omega
  obtain ⟨x, y, hx, hy, hne⟩ := Finset.one_lt_card_iff.mp hcard
  exact ⟨x, y, by simpa [acceptedWords, code] using hx,
    by simpa [acceptedWords, code] using hy, hne⟩

/-- Two positions can hold a positive target digit in different coordinates. This gives a
simple arithmetic sufficient condition independent of hash-output surjectivity. -/
theorem exists_two_mem_code_of_small_target (v w target : ℕ)
    (hv : 2 ≤ v) (htarget : 0 < target) (hfit : target < 2 ^ w) :
    ∃ x y : Codeword v (2 ^ w),
      x ∈ code v w target ∧ y ∈ code v w target ∧ x ≠ y := by
  let zero : Fin v := ⟨0, by omega⟩
  let one : Fin v := ⟨1, by omega⟩
  let digit : Fin (2 ^ w) := ⟨target, hfit⟩
  let x : Codeword v (2 ^ w) := fun i => if i = zero then digit else 0
  let y : Codeword v (2 ^ w) := fun i => if i = one then digit else 0
  have hx : x ∈ code v w target := by
    change (∑ i, (x i).val) = target
    calc
      _ = ∑ i : Fin v, if i = zero then target else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i = zero <;> simp [x, digit, hi]
      _ = target := by simp
  have hy : y ∈ code v w target := by
    change (∑ i, (y i).val) = target
    calc
      _ = ∑ i : Fin v, if i = one then target else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i = one <;> simp [y, digit, hi]
      _ = target := by simp
  refine ⟨x, y, hx, hy, ?_⟩
  intro hxy
  have hzero := congrFun hxy zero
  have hne : zero ≠ one := by simp [zero, one]
  have : target = 0 := by simpa [x, y, hne, digit] using congrArg Fin.val hzero
  omega

/-- The simple two-position construction gives an explicit lower bound on the code size. -/
theorem acceptedCount_two_le_of_small_target (v w target : ℕ)
    (hv : 2 ≤ v) (htarget : 0 < target) (hfit : target < 2 ^ w) :
    2 ≤ acceptedCount v w target := by
  obtain ⟨x, y, hx, hy, hne⟩ :=
    exists_two_mem_code_of_small_target v w target hv htarget hfit
  have hcard : 1 < (acceptedWords v w target).card :=
    Finset.one_lt_card_iff.mpr ⟨x, y,
      by simpa [acceptedWords, code] using hx,
      by simpa [acceptedWords, code] using hy, hne⟩
  dsimp only [acceptedCount]
  omega

/-- The generating polynomial obtained by enumerating all bounded words. -/
private noncomputable def wordPolynomial (v w : ℕ) : Polynomial ℕ :=
  ∑ x : Codeword v (2 ^ w), Polynomial.X ^ (∑ i : Fin v, (x i).val)

/-- A generating-function monomial records the natural digit sum of a word. -/
private theorem coeff_wordPolynomial (v w target : ℕ) :
    (wordPolynomial v w).coeff target = acceptedCount v w target := by
  simp [wordPolynomial, acceptedCount, acceptedWords, digitSum, Polynomial.coeff_X_pow, eq_comm]

/-- Enumerating all length-`v` words multiplies the digit polynomial `v` times. -/
private theorem wordPolynomial_eq_pow (v w : ℕ) :
    wordPolynomial v w = digitPolynomial w ^ v := by
  induction v with
  | zero =>
      simp [wordPolynomial]
  | succ v ih =>
      have hreindex :
          wordPolynomial (v + 1) w =
            ∑ pair : Fin (2 ^ w) × Codeword v (2 ^ w),
              Polynomial.X ^
                (∑ i : Fin (v + 1),
                  ((Fin.cons pair.1 pair.2 : Codeword (v + 1) (2 ^ w)) i).val) := by
        unfold wordPolynomial
        exact (Equiv.sum_comp (Fin.consEquiv fun _ : Fin (v + 1) => Fin (2 ^ w))
          (fun x : Codeword (v + 1) (2 ^ w) =>
            Polynomial.X ^ (∑ i : Fin (v + 1), (x i).val))).symm
      rw [hreindex, Fintype.sum_prod_type]
      simp_rw [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, pow_add]
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul]
      change digitPolynomial w * wordPolynomial v w = digitPolynomial w ^ v * digitPolynomial w ^ 1
      rw [ih, pow_one]
      exact mul_comm _ _

/-- The generating polynomial coefficient is exactly the cardinality of target-sum words. -/
theorem coefficient_eq_acceptedCount (v w target : ℕ) :
    coefficient v w target = acceptedCount v w target := by
  rw [coefficient, ← wordPolynomial_eq_pow]
  exact coeff_wordPolynomial v w target

/-- The finite complement of the accepted target-sum words. -/
@[expose] def rejectedWords (v w target : ℕ) : Finset (Codeword v (2 ^ w)) :=
  Finset.univ.filter fun x => digitSum x ≠ target

/-- Accepted and rejected words partition the full finite output alphabet. -/
theorem card_rejectedWords_add_acceptedCount (v w target : ℕ) :
    (rejectedWords v w target).card + acceptedCount v w target =
      Fintype.card (Codeword v (2 ^ w)) := by
  classical
  simpa [rejectedWords, acceptedWords, acceptedCount, eq_comm, add_comm] using
    (Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Codeword v (2 ^ w))))
      (p := fun x => digitSum x ≠ target))

/-- Uniform mass of a finite output event. -/
@[expose] noncomputable def uniformEventMass (v w : ℕ)
    (event : Finset (Codeword v (2 ^ w))) : ℝ≥0∞ :=
  (event.card : ℝ≥0∞) * (Fintype.card (Codeword v (2 ^ w)) : ℝ≥0∞)⁻¹

/-- Uniform mass of words outside the target-sum code, expressed using the coefficient `η_T`. -/
@[expose] noncomputable def uniformRejectionMass (v w target : ℕ) : ℝ≥0∞ :=
  1 - (coefficient v w target : ℝ≥0∞) * (((2 ^ (w * v) : ℕ) : ℝ≥0∞))⁻¹

/-- The full output alphabet has cardinality `2^(wv)`. -/
theorem card_output (v w : ℕ) :
    Fintype.card (Codeword v (2 ^ w)) = 2 ^ (w * v) := by
  simp [Codeword, pow_mul]

/-- A uniform word is rejected with probability `1 - η_T / 2^(wv)`, as in Lemma 7 of DKKW25. -/
theorem uniformEventMass_rejectedWords (v w target : ℕ) :
    uniformEventMass v w (rejectedWords v w target) =
      uniformRejectionMass v w target := by
  have hcount := card_rejectedWords_add_acceptedCount v w target
  have htotal : (Fintype.card (Codeword v (2 ^ w)) : ℝ≥0∞) ≠ 0 := by
    rw [card_output]
    simp
  have hmass : uniformEventMass v w (rejectedWords v w target) +
      uniformEventMass v w (acceptedWords v w target) = 1 := by
    unfold uniformEventMass
    rw [← add_mul, ← Nat.cast_add]
    change (↑((rejectedWords v w target).card + acceptedCount v w target) : ℝ≥0∞) *
      (Fintype.card (Codeword v (2 ^ w)) : ℝ≥0∞)⁻¹ = 1
    rw [hcount]
    exact ENNReal.mul_inv_cancel htotal (by simp)
  have hsub := ENNReal.eq_sub_of_add_eq' (by simp : (1 : ℝ≥0∞) ≠ ∞) hmass
  have hcoef : (acceptedWords v w target).card = coefficient v w target := by
    simpa [acceptedCount] using (coefficient_eq_acceptedCount v w target).symm
  unfold uniformEventMass at hsub
  rw [hcoef, card_output] at hsub
  simpa only [uniformEventMass, uniformRejectionMass, card_output] using hsub

end IncomparableEncoding.TargetSum

/-! ## Target-sum error bound

`failureMass_le` is Lemma 7 of DKKW25. If the message hash is within statistical distance `ε` of
uniform (`TweakableHash.EpsilonUniform`), then one draw of the target-sum encoding fails with
probability at most `ε + 1 - η_T / 2^(wv)`. The bound holds for any randomizer sampler. Missing
sampler mass is not counted as failure; `IncomparableEncoding.ErrorAtMost` asks for a lossless
sampler separately.

## References

- Drake, Khovratovich, Kudinov and Wagner, *Hash-Based Multi-Signatures for Post-Quantum Ethereum*,
  [ePrint 2025/055](https://eprint.iacr.org/2025/055), Construction 6 and Lemma 7.
-/

namespace IncomparableEncoding.TargetSum

open IncomparableEncoding

open ENNReal

variable {m : Type → Type*} [Monad m] {PP M R E Tweak : Type} {v w target : ℕ}

/-- The probability that the hash output at tweak `tw` lands in `event`, over one draw of the
randomizer from `sample`. -/
@[expose] noncomputable def outputEventMass
    (p : Parameters PP M R E Tweak v w target)
    (runtime : ProbCompRuntime m) (sample : m R)
    (pp : PP) (tw : Tweak) (msg : M)
    (event : Finset (Codeword v (2 ^ w))) : ℝ≥0∞ :=
  runtime.evalDist
    ((fun r => decide (p.thf.eval pp tw (msg, r) ∈ event)) <$> sample) {true}

/-- `outputEventMass` is the mass of the event under the output distribution of the hash. -/
private theorem outputEventMass_eq_evalDist_apply
    (p : Parameters PP M R E Tweak v w target)
    (runtime : ProbCompRuntime m) (sample : m R)
    (pp : PP) (tw : Tweak) (msg : M) (event : Finset (Codeword v (2 ^ w))) :
    outputEventMass p runtime sample pp tw msg event =
      runtime.evalDist ((fun r => p.thf.eval pp tw (msg, r)) <$> sample) event := by
  let : MeasurableSpace R := ⊤
  unfold outputEventMass
  rw [runtime.evalDist_map _ Measurable.of_discrete sample,
    runtime.evalDist_map _ Measurable.of_discrete sample,
    MeasureTheory.Measure.map_apply Measurable.of_discrete (MeasurableSet.singleton true),
    MeasureTheory.Measure.map_apply Measurable.of_discrete event.measurableSet]
  congr 1
  ext r
  simp

/-- The uniform measure of an event is its `uniformEventMass`. -/
private theorem uniformOn_univ_apply_eq_uniformEventMass (event : Finset (Codeword v (2 ^ w))) :
    ProbabilityTheory.uniformOn Set.univ (event : Set (Codeword v (2 ^ w))) =
      uniformEventMass v w event := by
  rw [ProbabilityTheory.uniformOn_univ, MeasureTheory.Measure.count_apply_finset,
    uniformEventMass, div_eq_mul_inv]

/-- The encoding fails exactly when the hash output is a rejected word. -/
theorem failureMass_eq_rejectedEventMass
    (p : Parameters PP M R E Tweak v w target)
    (runtime : ProbCompRuntime m) (sample : m R)
    (pp : PP) (msg : M) (ep : E) :
    (encoding p).failureMass runtime sample pp msg ep =
      outputEventMass p runtime sample pp (p.epochToTweak ep) msg (rejectedWords v w target) := by
  rw [IncomparableEncoding.failureMass_eq_probability]
  have hobs : (fun r => ((encoding p).encode pp msg r ep).isNone) =
      fun r => decide (p.thf.eval pp (p.epochToTweak ep) (msg, r) ∈ rejectedWords v w target) := by
    funext r
    by_cases h : digitSum (p.thf.eval pp (p.epochToTweak ep) (msg, r)) = target <;>
      simp [encoding, rejectedWords, h]
  rw [hobs]
  rfl

/-- Lemma 7 of DKKW25: if the message hash is `ε`-uniform, then one draw of the target-sum
encoding fails with probability at most `ε + 1 - η_T / 2^(wv)`. -/
theorem failureMass_le
    (p : Parameters PP M R E Tweak v w target)
    (runtime : ProbCompRuntime m) (sample : m R) (ε : ℝ≥0∞)
    (hε : p.thf.EpsilonUniform runtime sample ε) (pp : PP) (msg : M) (ep : E) :
    (encoding p).failureMass runtime sample pp msg ep ≤
      ε + uniformRejectionMass v w target := by
  have hdist := (MeasureTheory.Measure.absDiff_apply_le_statEDist
    (runtime.evalDist ((fun r => p.thf.eval pp (p.epochToTweak ep) (msg, r)) <$> sample))
    (ProbabilityTheory.uniformOn Set.univ) (rejectedWords v w target).measurableSet).trans
    (hε pp (p.epochToTweak ep) msg)
  rw [uniformOn_univ_apply_eq_uniformEventMass, uniformEventMass_rejectedWords] at hdist
  rw [failureMass_eq_rejectedEventMass, outputEventMass_eq_evalDist_apply, add_comm]
  exact (ENNReal.absDiff_le_iff.mp hdist).1

/-- Lemma 7 of DKKW25 as an error bound: with a lossless randomizer sampler and an `ε`-uniform
message hash, the target-sum encoding has error at most `ε + 1 - η_T / 2^(wv)`. -/
theorem errorAtMost
    (p : Parameters PP M R E Tweak v w target)
    (runtime : ProbCompRuntime m) (sample : m R) (ε : ℝ≥0∞)
    (hl : LosslessSampler runtime sample) (hε : p.thf.EpsilonUniform runtime sample ε) :
    (encoding p).ErrorAtMost runtime sample (ε + uniformRejectionMass v w target) :=
  ⟨hl, failureMass_le p runtime sample ε hε⟩

end IncomparableEncoding.TargetSum

/-! ## Target-collision resistance of the target-sum encoding

`bridge` connects the target-sum encoding to its message hash: the encoding accepts a hash output
when its digit sum is `target`, and the word is the hash output itself. `advantage_le_hash` then
bounds the target-collision advantage against the encoding by the SM-DT-rTCR advantage against the
message hash (Lemma 8 of DKKW25). The bound uses the hash's own seed sampler `thf.seedGen` and the
same record and retry capacities, including zero. A challenge whose retries all fail still uses up
a record.

## References

- Drake, Khovratovich, Kudinov and Wagner, *Hash-Based Multi-Signatures for Post-Quantum Ethereum*,
  [ePrint 2025/055](https://eprint.iacr.org/2025/055), Construction 6 and Lemma 8. The statement of
  Lemma 8 names Construction 5, but the lemma is about the target-sum encoding, Construction 6.
-/

namespace IncomparableEncoding.TargetSum

open IncomparableEncoding TargetCollisionReduction

variable {PP M R E Tweak : Type} {v w target : ℕ}

/-- The target-sum encoding as a `Bridge`: a hash output is accepted when its digit sum is
`target`, and its word is the hash output itself. -/
@[expose] def bridge (params : Parameters PP M R E Tweak v w target)
    (hEpoch : Function.Injective params.epochToTweak) :
    Bridge PP M R E Tweak (Codeword v (2 ^ w)) v (2 ^ w) where
  enc := encoding params
  th := params.thf
  epochToTweak := params.epochToTweak
  epochToTweak_injective := hEpoch
  accepts := accepts target
  word := id
  word_injective := Function.injective_id
  encode_eq := by
    intro pp msg r ep
    simp [encoding, accepts]

/-- Lemma 8 of DKKW25: a target-collision adversary against the target-sum encoding gives an
SM-DT-rTCR adversary against the message hash, with predicate `accepts target`, with at least the
same advantage, at the same record and retry capacities. -/
theorem advantage_le_hash [SampleableType R]
    [DecidableEq M] [DecidableEq R] [DecidableEq E] [DecidableEq Tweak]
    (params : Parameters PP M R E Tweak v w target)
    (hEpoch : Function.Injective params.epochToTweak) (p K : ℕ)
    (source : TargetCollisionResistance.Adversary
      (encodingProblem (bridge params hEpoch) p K)) :
    TargetCollisionResistance.advantage source ≤
      TweakableHash.SM_DT_RTCR_Advantage
        (reduction (bridge params hEpoch) p K source) :=
  TargetCollisionReduction.advantage_le_hash (bridge params hEpoch) p K source

end IncomparableEncoding.TargetSum
