/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import VCVio.CryptoFoundations.IncomparableEncoding.Basic
public import VCVio.Algorithms.ComplementaryChecksum.Basic
public import ToMathlib.Data.Nat.Digits
public import Mathlib.Data.Nat.Log
public import VCVio.CryptoFoundations.IncomparableEncoding.Error
public import VCVio.CryptoFoundations.TweakableHash
public import VCVio.CryptoFoundations.IncomparableEncoding.TargetCollisionReduction

/-!
# Winternitz encoding

The Winternitz encoding is Construction 5 of DKKW25.

The file has three parts: the checksum words and the proof that they form one incomparable code,
the encoding and its zero error (Lemma 5, `failureMass_eq_zero` and `errorAtMost_zero`), and the
bridge to the message hash with the target-collision bound (Lemma 6, `advantage_le_hash`).

## References

- Drake, Khovratovich, Kudinov and Wagner, *Hash-Based Multi-Signatures for Post-Quantum Ethereum*,
  [ePrint 2025/055](https://eprint.iacr.org/2025/055), Construction 5, Lemmas 5 and 6.
-/

public section

/-! ## Winternitz checksum words

A Winternitz word is a payload of `n₀` base-`2^w` digits followed by the low-first digits of its
complementary checksum. The checksum has `checksumWidth n₀ w` digits, as in Construction 5 of
DKKW25. `incomparableCode_checksumWordCode` shows that all such words form one incomparable code,
using the checksum rigidity law of `VCVio.Algorithms.ComplementaryChecksum`.

## References

- Drake, Khovratovich, Kudinov and Wagner, *Hash-Based Multi-Signatures for Post-Quantum Ethereum*,
  [ePrint 2025/055](https://eprint.iacr.org/2025/055), Construction 5.
-/

namespace IncomparableEncoding.Winternitz

open IncomparableEncoding VCVio.Algorithms

/-- The greatest possible sum of `n₀` base-`2^w` payload digits. -/
@[expose] def maximum (n₀ w : ℕ) : ℕ := n₀ * (2 ^ w - 1)

/-- The number of base-`2^w` digits needed to write `maximum n₀ w`. -/
@[expose] def checksumWidth (n₀ w : ℕ) : ℕ :=
  ComplementaryChecksum.width (2 ^ w) n₀

/-- Every complementary checksum fits in the selected digit width. -/
theorem maximum_lt_pow_width (n₀ w : ℕ) (hw : 0 < w) :
    maximum n₀ w < (2 ^ w) ^ checksumWidth n₀ w :=
  ComplementaryChecksum.mul_pred_lt_pow_width (Nat.one_lt_two_pow hw.ne') n₀

/-- The complementary checksum `maximum n₀ w - payload.digitSum`. -/
@[expose] def complement {n₀ w : ℕ} (payload : Codeword n₀ (2 ^ w)) : ℕ :=
  maximum n₀ w - payload.digitSum

/-- The complement is the shared complementary checksum `ComplementaryChecksum.value` of the
payload digits. -/
theorem complement_eq_value {n₀ w : ℕ} (payload : Codeword n₀ (2 ^ w)) :
    complement payload =
      ComplementaryChecksum.value (2 ^ w) (List.ofFn fun i => (payload i).val) := by
  have h := ComplementaryChecksum.value_add_sum_eq (2 ^ w)
    (List.ofFn fun i => (payload i).val) (by
      intro d hd
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd
      exact (payload i).isLt)
  rw [List.sum_ofFn, List.length_ofFn] at h
  simp only [complement, maximum, Codeword.digitSum]
  omega

/-- The checksum is in the representable range for the selected width. -/
theorem complement_lt_pow_width {n₀ w : ℕ} (hw : 0 < w)
    (payload : Codeword n₀ (2 ^ w)) :
    complement payload < (2 ^ w) ^ checksumWidth n₀ w := by
  have h := ComplementaryChecksum.value_lt_pow_width (Nat.one_lt_two_pow hw.ne')
    (List.ofFn fun i => (payload i).val)
  rw [List.length_ofFn, ← complement_eq_value payload] at h
  exact h

/-- The checksum digit at coordinate `i` is digit `i` of the complement, counted from the low end.
-/
@[expose] def checksum {n₀ w : ℕ} (payload : Codeword n₀ (2 ^ w)) :
    Codeword (checksumWidth n₀ w) (2 ^ w) :=
  fun i => ⟨complement payload / (2 ^ w) ^ i.val % (2 ^ w),
    Nat.mod_lt _ (by positivity : 0 < 2 ^ w)⟩

/-- The checksum digits are the padded low-first base-`2^w` digits of the complement. -/
theorem checksum_eq_padded_digits {n₀ w : ℕ} (hw : 0 < w)
    (payload : Codeword n₀ (2 ^ w)) :
    (List.ofFn fun i => (checksum payload i).val) =
      Nat.digitsAppend (2 ^ w) (checksumWidth n₀ w) (complement payload) :=
  (Nat.digitsAppend_eq_ofFn _ _ _ (Nat.one_lt_two_pow hw.ne')
    (complement_lt_pow_width hw payload)).symm

/-- The checksum digits decode to the complement. -/
theorem ofDigits_checksum {n₀ w : ℕ} (hw : 0 < w)
    (payload : Codeword n₀ (2 ^ w)) :
    Nat.ofDigits (2 ^ w) (List.ofFn fun i => (checksum payload i).val) =
      complement payload := by
  have h := ComplementaryChecksum.ofDigits_digitsAppend_value (Nat.one_lt_two_pow hw.ne')
    (List.ofFn fun i => (payload i).val)
  rw [List.length_ofFn, ← complement_eq_value payload] at h
  rw [checksum_eq_padded_digits hw]
  exact h

/-- The payload followed by its checksum digits. -/
@[expose] def word {n₀ w : ℕ} (payload : Codeword n₀ (2 ^ w)) :
    Codeword (n₀ + checksumWidth n₀ w) (2 ^ w) :=
  Fin.append payload (checksum payload)

/-- The code of all checksum words, one for each payload. -/
@[expose] def checksumWordCode (n₀ w : ℕ) : Set (Codeword (n₀ + checksumWidth n₀ w) (2 ^ w)) :=
  Set.range (word (n₀ := n₀) (w := w))

/-- If one checksum word is coordinatewise at most another, the two words are equal. -/
theorem word_eq_of_le {n₀ w : ℕ} (hw : 0 < w)
    (xs ys : Codeword n₀ (2 ^ w))
    (hle : ∀ i, word xs i ≤ word ys i) : word xs = word ys := by
  have hp : ∀ i, xs i ≤ ys i := by
    intro i
    simpa [word] using hle (Fin.castAdd (checksumWidth n₀ w) i)
  have hc : ∀ i, checksum xs i ≤ checksum ys i := by
    intro i
    simpa [word] using hle (Fin.natAdd n₀ i)
  have hdigits : List.Forall₂ (· ≤ ·) (List.ofFn fun i => (checksum xs i).val)
      (List.ofFn fun i => (checksum ys i).val) := by
    apply List.forall₂_of_length_eq_of_get
    · simp
    · intro i h₁ _
      simpa using hc ⟨i, by simpa using h₁⟩
  rw [checksum_eq_padded_digits hw, checksum_eq_padded_digits hw, complement_eq_value,
    complement_eq_value] at hdigits
  exact congrArg word (ComplementaryChecksum.fin_eq_of_le_of_digitsAppend_le
    (Nat.one_lt_two_pow hw.ne') xs ys hp hdigits)

/-- Distinct checksum words are incomparable. At `w = 0` every digit lies in `Fin 1`, so there are
no distinct words. -/
theorem incomparableCode_checksumWordCode (n₀ w : ℕ) :
    IncomparableCode (checksumWordCode n₀ w) := by
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · intro x _ y _ hne
    refine absurd (funext fun i => Fin.ext ?_) hne
    have hx : (x i).val < 1 := (x i).isLt
    have hy : (y i).val < 1 := (y i).isLt
    omega
  have strict : ∀ {a b : Codeword (n₀ + checksumWidth n₀ w) (2 ^ w)},
      a ∈ checksumWordCode n₀ w → b ∈ checksumWordCode n₀ w → a ≠ b → ∃ i, a i < b i := by
    rintro _ _ ⟨pa, rfl⟩ ⟨pb, rfl⟩ hab
    by_contra h
    push Not at h
    exact hab (word_eq_of_le hw pb pa h).symm
  intro x hx y hy hne
  exact ⟨strict hx hy hne, strict hy hx hne.symm⟩

/-- Positive payload length and digit width give two distinct checksum words. -/
theorem exists_two_mem_checksumWordCode {n₀ w : ℕ} (hn : 0 < n₀) (hw : 0 < w) :
    ∃ x y : Codeword (n₀ + checksumWidth n₀ w) (2 ^ w),
      x ∈ checksumWordCode n₀ w ∧ y ∈ checksumWordCode n₀ w ∧ x ≠ y := by
  let zero : Codeword n₀ (2 ^ w) := fun _ => ⟨0, by positivity⟩
  let one : Codeword n₀ (2 ^ w) := fun _ => ⟨1, Nat.one_lt_two_pow hw.ne'⟩
  refine ⟨word zero, word one, ⟨zero, rfl⟩, ⟨one, rfl⟩, ?_⟩
  intro heq
  have hcoord := congrFun heq (Fin.castAdd (checksumWidth n₀ w) (⟨0, hn⟩ : Fin n₀))
  have hval := congrArg Fin.val hcoord
  simp only [word, Fin.append_left] at hval
  simp [zero, one] at hval

end IncomparableEncoding.Winternitz

/-! ## Winternitz incomparable encoding

The Winternitz encoding (Construction 5 of DKKW25) hashes the message and randomizer with a
tweakable hash to get a payload, and returns the payload with its checksum digits appended. It
never fails, so `failureMass_eq_zero` shows that its error is zero for every sampler (Lemma 5).

## References

- Drake, Khovratovich, Kudinov and Wagner, *Hash-Based Multi-Signatures for Post-Quantum Ethereum*,
  [ePrint 2025/055](https://eprint.iacr.org/2025/055), Construction 5 and Lemma 5.
-/

namespace IncomparableEncoding.Winternitz

open IncomparableEncoding

/-- Parameters of the Winternitz encoding, including the tweakable message hash.
The hash bundle contains `seedGen`. The encoding takes the public seed as an argument and does not
require `seedGen` to agree with how a surrounding scheme samples its public seed. -/
structure Parameters (PP M R E Tweak : Type) (n₀ w : ℕ) where
  /-- The tweakable message hash returns exactly `n₀` bounded payload digits. -/
  thf : TweakableHash PP Tweak (M × R) (Codeword n₀ (2 ^ w))
  /-- The public epoch-to-tweak map. -/
  epochToTweak : E → Tweak

variable {PP M R E Tweak : Type} {n₀ w : ℕ}

/-- The Winternitz encoding: the hash payload followed by its checksum digits. It never fails.
Its code `checksumWordCode n₀ w` contains every checksum word, including words the hash never
outputs. -/
@[expose] def encoding (p : Parameters PP M R E Tweak n₀ w) :
    IncomparableEncoding PP M R E (n₀ + checksumWidth n₀ w) (2 ^ w) where
  code := checksumWordCode n₀ w
  incomparable := incomparableCode_checksumWordCode n₀ w
  encode pp msg r ep := some (word (p.thf.eval pp (p.epochToTweak ep) (msg, r)))
  mem_code_of_encode_eq_some := by
    intro pp msg r ep x h
    exact ⟨_, Option.some.inj h⟩

/-- Lemma 5 of DKKW25: the Winternitz encoding fails with probability zero, for every randomizer
sampler. -/
theorem failureMass_eq_zero {m : Type → Type*} [Monad m]
    (p : Parameters PP M R E Tweak n₀ w)
    (runtime : ProbCompRuntime m) (sample : m R) (pp : PP) (msg : M) (ep : E) :
    (encoding p).failureMass runtime sample pp msg ep = 0 := by
  rw [IncomparableEncoding.failureMass_eq_probability]
  let : MeasurableSpace R := ⊤
  rw [runtime.evalDist_map _ Measurable.of_discrete sample,
    MeasureTheory.Measure.map_apply Measurable.of_discrete (MeasurableSet.singleton true)]
  have hempty : (fun r => ((encoding p).encode pp msg r ep).isNone) ⁻¹' ({true} : Set Bool) =
      ∅ := by
    ext r
    simp [encoding]
  rw [hempty]
  simp

/-- Lemma 5 of DKKW25 as an error bound: with a lossless randomizer sampler the Winternitz encoding
has error zero. -/
theorem errorAtMost_zero {m : Type → Type*} [Monad m]
    (p : Parameters PP M R E Tweak n₀ w)
    (runtime : ProbCompRuntime m) (sample : m R) (hl : LosslessSampler runtime sample) :
    (encoding p).ErrorAtMost runtime sample 0 :=
  ⟨hl, fun pp msg ep => (failureMass_eq_zero p runtime sample pp msg ep).le⟩

end IncomparableEncoding.Winternitz

/-! ## Target-collision resistance of the Winternitz encoding

`bridge` connects the Winternitz encoding to its message hash, with every hash output accepted.
`advantage_le_hash` then bounds the target-collision advantage against the encoding by the
SM-DT-rTCR advantage against the message hash (Lemma 6 of DKKW25). The bound uses the hash's own
seed sampler `thf.seedGen` and the same record and retry capacities, including zero.

## References

- Drake, Khovratovich, Kudinov and Wagner, *Hash-Based Multi-Signatures for Post-Quantum Ethereum*,
  [ePrint 2025/055](https://eprint.iacr.org/2025/055), Construction 5 and Lemma 6.
-/

namespace IncomparableEncoding.Winternitz

open IncomparableEncoding TargetCollisionReduction

variable {PP M R E Tweak : Type} {n₀ w : ℕ}

/-- The checksum word determines its payload. -/
theorem word_injective : Function.Injective (word (n₀ := n₀) (w := w)) := by
  intro x y h
  funext i
  simpa [word] using congrFun h (Fin.castAdd (checksumWidth n₀ w) i)

/-- The Winternitz encoding as a `Bridge`: every hash output is accepted, and its word is the
payload followed by its checksum digits. -/
@[expose] def bridge (params : Parameters PP M R E Tweak n₀ w)
    (hEpoch : Function.Injective params.epochToTweak) :
    Bridge PP M R E Tweak (Codeword n₀ (2 ^ w)) (n₀ + checksumWidth n₀ w) (2 ^ w) where
  enc := encoding params
  th := params.thf
  epochToTweak := params.epochToTweak
  epochToTweak_injective := hEpoch
  accepts := fun _ => true
  word := word
  word_injective := word_injective
  encode_eq _ _ _ _ := rfl

/-- Lemma 6 of DKKW25: a target-collision adversary against the Winternitz encoding gives an
SM-DT-rTCR adversary against the message hash with at least the same advantage, at the same
record and retry capacities. -/
theorem advantage_le_hash [SampleableType R]
    [DecidableEq M] [DecidableEq R] [DecidableEq E] [DecidableEq Tweak]
    (params : Parameters PP M R E Tweak n₀ w)
    (hEpoch : Function.Injective params.epochToTweak) (p K : ℕ)
    (source : TargetCollisionResistance.Adversary
      (encodingProblem (bridge params hEpoch) p K)) :
    TargetCollisionResistance.advantage source ≤
      TweakableHash.SM_DT_RTCR_Advantage
        (reduction (bridge params hEpoch) p K source) :=
  TargetCollisionReduction.advantage_le_hash (bridge params hEpoch) p K source

end IncomparableEncoding.Winternitz
