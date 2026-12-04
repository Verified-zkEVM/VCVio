/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import VCVio.CryptoFoundations.IncomparableEncoding.Winternitz
public import VCVio.CryptoFoundations.IncomparableEncoding.TargetSum

/-!
# Concrete encoding instances

Small words check the checksum carry and low-first digit order, incomparability of two checksum
words, the checksum words at digit width zero, target-sum acceptance and rejection, the exact
failure probability of a toy target-sum encoding under a uniform randomizer, and the counts and
coefficients of small targets.
-/

public section

namespace VCVioTest.InstanceProbe

open IncomparableEncoding

/-- The small payload `(1,1)` without vector-notation dependencies. -/
@[expose] def oneOne : Codeword 2 4 := fun _ => 1

/-- The small payload `(1,2)` without vector-notation dependencies. -/
@[expose] def oneTwo : Codeword 2 4 := fun i => if i = 0 then 1 else 2

/-- The all-zero two-digit word. -/
@[expose] def zeroZero : Codeword 2 4 := fun _ => 0

/-- The small payload `(2,1)`, the digit reversal of `oneTwo`. -/
@[expose] def twoOne : Codeword 2 4 := fun i => if i = 0 then 2 else 1

/-- Two radix-four payload digits need two checksum digits. -/
theorem checksum_width_two_two : Winternitz.checksumWidth 2 2 = 2 := by decide

/-- The complement of `(1,1)` is four, encoded low-first as `(0,1)`. -/
theorem checksum_carry :
    (Winternitz.checksum (w := 2) oneOne ⟨0, by decide⟩).val = 0 ∧
    (Winternitz.checksum (w := 2) oneOne ⟨1, by decide⟩).val = 1 := by
  have hrec := Winternitz.ofDigits_checksum (n₀ := 2) (w := 2) (by decide) oneOne
  have hcomp : Winternitz.complement (w := 2) oneOne = 4 := by
    decide
  simp only [checksum_width_two_two, hcomp] at hrec
  simp only [List.ofFn_succ, List.ofFn_zero, Nat.ofDigits_cons,
    Nat.ofDigits_nil, mul_zero, add_zero] at hrec
  have hzero := (Winternitz.checksum (w := 2) oneOne ⟨0, by decide⟩).isLt
  have hone := (Winternitz.checksum (w := 2) oneOne ⟨1, by decide⟩).isLt
  norm_num at hrec hzero hone
  change (Winternitz.checksum (w := 2) oneOne ⟨0, by decide⟩).val +
    4 * (Winternitz.checksum (w := 2) oneOne ⟨1, by decide⟩).val = 4 at hrec
  omega

/-- Changing the payload changes its appended word even across a checksum carry. -/
theorem distinct_checksum_words :
    Winternitz.word (w := 2) oneOne ≠ Winternitz.word (w := 2) oneTwo := by
  decide

/-- Both words belong to the all-payload checksum-word range and are incomparable. -/
theorem distinct_checksum_words_incomparable :
    IncomparableWords (Winternitz.word (w := 2) oneOne) (Winternitz.word (w := 2) oneTwo) :=
  Winternitz.incomparableCode_checksumWordCode 2 2
    ⟨oneOne, rfl⟩ ⟨oneTwo, rfl⟩ distinct_checksum_words

/-- Payload length two and digit width two give two distinct checksum words. -/
theorem two_checksum_codewords :
    ∃ x y : Codeword (2 + Winternitz.checksumWidth 2 2) (2 ^ 2),
      x ∈ Winternitz.checksumWordCode 2 2 ∧ y ∈ Winternitz.checksumWordCode 2 2 ∧ x ≠ y :=
  Winternitz.exists_two_mem_checksumWordCode (by decide) (by decide)

/-- At digit width zero every digit is `0`, so all checksum words are equal. -/
theorem zero_width_checksum_words_eq (xs ys : Codeword 2 (2 ^ 0)) :
    Winternitz.word xs = Winternitz.word ys := by
  decide +revert

/-- The checksum words at digit width zero form an incomparable code. -/
theorem zero_width_checksumWordCode_incomparable :
    IncomparableCode (Winternitz.checksumWordCode 2 0) :=
  Winternitz.incomparableCode_checksumWordCode 2 0

/-- A checksum instance with a biased public seed and a two-word message-hash range. -/
@[expose] def toyWinternitzParameters :
    Winternitz.Parameters Bool PUnit Bool PUnit PUnit 2 2 where
  thf := {
    seedGen := do
      let r ← $ᵗ (Fin 3)
      return r != 0
    eval := fun _ _ (_, r) => if r then oneOne else oneTwo
  }
  epochToTweak := fun _ => PUnit.unit

/-- The Winternitz encoding returns the hash payload with its checksum digits. -/
theorem checksum_encoding_returns_word :
    (Winternitz.encoding toyWinternitzParameters).encode true PUnit.unit false PUnit.unit =
      some (Winternitz.word oneTwo) := rfl

/-- A sum-three word belongs to the target-sum code. -/
theorem target_sum_accepts :
    oneTwo ∈ TargetSum.code 2 2 3 := by
  change Codeword.digitSum oneTwo = 3
  decide

/-- A sum-zero word is rejected when the target is three. -/
theorem target_sum_rejects :
    zeroZero ∉ TargetSum.code 2 2 3 := by
  change Codeword.digitSum zeroZero ≠ 3
  decide

/-- The sum-three words `(1,2)` and `(2,1)` are incomparable as members of the target-sum code. -/
theorem target_sum_words_incomparable : IncomparableWords oneTwo twoOne :=
  TargetSum.incomparableCode_code 2 2 3 target_sum_accepts
    (show Codeword.digitSum twoOne = 3 by decide) (by decide)

/-- Radix four, length two and target three meet the small-target condition, so the target-sum
code has two distinct words. -/
theorem two_target_sum_codewords :
    ∃ x y : Codeword 2 (2 ^ 2),
      x ∈ TargetSum.code 2 2 3 ∧ y ∈ TargetSum.code 2 2 3 ∧ x ≠ y :=
  TargetSum.exists_two_mem_code_of_small_target 2 2 3 le_rfl (by decide) (by decide)

/-- A two-input toy THF exposes the target-sum accept and fail branches. -/
@[expose] def toyTargetParameters :
    TargetSum.Parameters PUnit PUnit Bool PUnit PUnit 2 2 3 where
  thf := {
    seedGen := pure PUnit.unit
    eval := fun _ _ (_, r) => if r then oneTwo else zeroZero
  }
  epochToTweak := fun _ => PUnit.unit

/-- A target-sum hash output returns its word. -/
theorem target_encoding_accepts :
    (TargetSum.encoding toyTargetParameters).encode
      PUnit.unit PUnit.unit true PUnit.unit = some oneTwo :=
  (TargetSum.encode_eq_some_iff toyTargetParameters
    PUnit.unit PUnit.unit true PUnit.unit oneTwo).2 ⟨rfl, by decide⟩

/-- A non-target hash output returns explicit failure. -/
theorem target_encoding_rejects :
    (TargetSum.encoding toyTargetParameters).encode
      PUnit.unit PUnit.unit false PUnit.unit = none := by
  rw [TargetSum.encode_eq_none_iff]
  decide

/-- Under a uniform randomizer, the toy target-sum encoding fails with probability exactly `1/2`:
randomizer `false` gives a word with digit sum zero. -/
theorem target_failureMass_uniform :
    (TargetSum.encoding toyTargetParameters).failureMass ProbCompRuntime.probComp ($ᵗ Bool)
      PUnit.unit PUnit.unit PUnit.unit = 1 / 2 := by
  let : MeasurableSpace Bool := ⊤
  rw [failureMass_eq_probability,
    ProbCompRuntime.probComp.evalDist_map _ Measurable.of_discrete,
    MeasureTheory.Measure.map_apply Measurable.of_discrete (MeasurableSet.singleton true)]
  have hpre : (fun r => ((TargetSum.encoding toyTargetParameters).encode
      PUnit.unit PUnit.unit r PUnit.unit).isNone) ⁻¹' ({true} : Set Bool) = {false} := by
    ext r
    cases r
    · simp [target_encoding_rejects]
    · simp [target_encoding_accepts]
  rw [hpre, ProbCompRuntime.probComp_evalDist,
    SampleableType.evalDist_uniformSample_singleton]
  simp

/-- Target seven cannot be reached by two radix-four digits. -/
theorem impossible_target_count : TargetSum.acceptedCount 2 2 7 = 0 := by
  decide

/-- The generating-polynomial coefficient is zero for the same impossible target. -/
theorem impossible_target_coefficient : TargetSum.coefficient 2 2 7 = 0 := by
  rw [TargetSum.coefficient_eq_acceptedCount]
  exact impossible_target_count

/-- Four radix-four words of length two have digit sum three. -/
theorem target_count_four : TargetSum.acceptedCount 2 2 3 = 4 := by decide

/-- Twelve of the sixteen radix-four words of length two have a digit sum other than three. -/
theorem target_rejected_count_twelve : (TargetSum.rejectedWords 2 2 3).card = 12 := by
  have h := TargetSum.card_rejectedWords_add_acceptedCount 2 2 3
  rw [target_count_four, TargetSum.card_output] at h
  norm_num at h
  omega

/-- Two radix-four words of length two have digit sum five: `(2,3)` and `(3,2)`. -/
theorem target_count_five : TargetSum.acceptedCount 2 2 5 = 2 := by decide

/-- Target five is not below the radix four, but its acceptance count still gives two distinct
target-sum codewords. -/
theorem two_target_five_codewords :
    ∃ x y : Codeword 2 (2 ^ 2),
      x ∈ TargetSum.code 2 2 5 ∧ y ∈ TargetSum.code 2 2 5 ∧ x ≠ y :=
  TargetSum.exists_two_mem_code_of_two_le_acceptedCount 2 2 5 target_count_five.ge

/-- The same acceptance count is the generating-polynomial coefficient. -/
theorem target_coefficient_four : TargetSum.coefficient 2 2 3 = 4 := by
  rw [TargetSum.coefficient_eq_acceptedCount]
  exact target_count_four

/-- The rejection mass `1 - η_T / 2^(wv)` at target three is the share of the twelve rejected
words among the sixteen radix-four words of length two. -/
theorem target_uniformRejectionMass_eq :
    TargetSum.uniformRejectionMass 2 2 3 = 12 * (16 : ENNReal)⁻¹ := by
  rw [← TargetSum.uniformEventMass_rejectedWords, TargetSum.uniformEventMass,
    target_rejected_count_twelve, TargetSum.card_output]
  norm_num

/-- The empty word is the unique word at target zero. -/
theorem empty_word_count : TargetSum.acceptedCount 0 0 0 = 1 := by decide

/-- The empty word cannot attain a positive target. -/
theorem empty_word_impossible : TargetSum.acceptedCount 0 0 1 = 0 := by decide

/-- A singleton digit alphabet has only the zero word. -/
theorem zero_width_count : TargetSum.acceptedCount 2 0 0 = 1 := by decide

/-- A one-digit zero word fails the target-sum test at target one. -/
theorem target_single_digit_rejected :
    TargetSum.accepts 1 (v := 1) (radix := 2) (fun _ => 0) = false := by
  decide

/-- The hash returns its randomizer, so a uniform randomizer gives a uniform hash output. -/
@[expose] def identityTargetParameters :
    TargetSum.Parameters PUnit PUnit (Codeword 2 (2 ^ 2)) PUnit PUnit 2 2 3 where
  thf := { seedGen := pure PUnit.unit, eval := fun _ _ (_, r) => r }
  epochToTweak := fun _ => PUnit.unit

/-- With that hash and a uniform randomizer, the hash output distribution is uniform, so
`TweakableHash.EpsilonUniform` holds at `ε = 0`. -/
theorem identity_epsilonUniform_zero :
    identityTargetParameters.thf.EpsilonUniform ProbCompRuntime.probComp
      ($ᵗ (Codeword 2 (2 ^ 2))) 0 := by
  intro pk t msg
  have hid : (fun r => identityTargetParameters.thf.eval pk t (msg, r)) = id := rfl
  rw [hid, id_map, ProbCompRuntime.probComp_evalDist, SampleableType.evalDist_uniformSample]
  exact (MeasureTheory.Measure.statEDist_self _).le

/-- Lemma 7 at this witness: the failure mass is at most the uniform rejection mass, which is
below one because four of the sixteen words have digit sum three. -/
theorem identity_failureMass_lt_one (pp msg ep : PUnit) :
    (TargetSum.encoding identityTargetParameters).failureMass ProbCompRuntime.probComp
      ($ᵗ (Codeword 2 (2 ^ 2))) pp msg ep < 1 := by
  have h := TargetSum.failureMass_le identityTargetParameters ProbCompRuntime.probComp
    ($ᵗ (Codeword 2 (2 ^ 2))) 0 identity_epsilonUniform_zero pp msg ep
  have hc : TargetSum.coefficient 2 2 3 = 4 := by
    rw [TargetSum.coefficient_eq_acceptedCount]
    decide
  have hmass : TargetSum.uniformRejectionMass 2 2 3 < 1 := by
    rw [TargetSum.uniformRejectionMass, hc]
    exact ENNReal.sub_lt_self (by simp) (by simp) (by simp)
  rw [zero_add] at h
  exact h.trans_lt hmass

/-- The error bound of Lemma 5 for the Winternitz instance, with the uniform randomizer sampler. -/
theorem toyWinternitz_errorAtMost_zero :
    (Winternitz.encoding toyWinternitzParameters).ErrorAtMost ProbCompRuntime.probComp
      ($ᵗ Bool) 0 :=
  Winternitz.errorAtMost_zero toyWinternitzParameters ProbCompRuntime.probComp _
    (by simp [LosslessSampler])

/-- The error bound of Lemma 7 at this witness, with the uniform randomizer sampler. -/
theorem identity_errorAtMost :
    (TargetSum.encoding identityTargetParameters).ErrorAtMost ProbCompRuntime.probComp
      ($ᵗ (Codeword 2 (2 ^ 2))) (0 + TargetSum.uniformRejectionMass 2 2 3) :=
  TargetSum.errorAtMost identityTargetParameters ProbCompRuntime.probComp _ 0
    (by simp [LosslessSampler]) identity_epsilonUniform_zero

/-- There are nine words of length two over radix three. -/
theorem card_output_two_three : Fintype.card (Codeword 2 3) = 9 :=
  (TargetSum.card_output 2 3).trans (by norm_num)

end VCVioTest.InstanceProbe
