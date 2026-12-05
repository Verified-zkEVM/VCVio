/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/

module
public import HashSig.GXMSS.EncodingCompleteness
public import VCVioTest.IncomparableEncoding.Instances

/-!
# Correctness at the Winternitz and target-sum encodings

A finite hash instance at every height carries two small encodings with epochs `Fin (2 ^ h)`.
At the Winternitz encoding every generated key signs and verifies with mass one for every
positive retry budget, and the joint experiment succeeds with mass one at one retry. With zero
retries no key is complete, so the bound `0 ^ K` is one there. At the target-sum encoding with
the identity message hash, the one-attempt error bound `TargetSum.uniformRejectionMass 2 2 3` is
three quarters, and the per-key and joint bounds are `(3 / 4) ^ K`.
-/

public section

namespace GXMSS.EncodingCompletenessTest

open IncomparableEncoding IncomparableEncoding.InstanceProbe ENNReal OracleComp

/-- A finite hash instance whose tweaks are the chain and tree index rectangles themselves. -/
@[expose] def hash (h w v : ℕ) : HashInstance Unit
    ((Fin (2 ^ h) × Fin v × Fin (2 ^ w - 1)) ⊕ (Fin (h + 1) × Fin (2 ^ h)))
    (Bool ⊕ ((Bool × Bool) ⊕ (Fin v → Bool))) Bool h w v where
  thf := ⟨pure (), fun _ _ input => match input with | .inl x => !x | .inr _ => false⟩
  digestInput := ⟨Sum.inl, Sum.inl_injective⟩
  pairInput := ⟨fun pair => Sum.inr (Sum.inl pair),
    Function.Injective.comp Sum.inr_injective Sum.inl_injective⟩
  vectorInput := ⟨fun vector => Sum.inr (Sum.inr vector),
    Function.Injective.comp Sum.inr_injective Sum.inr_injective⟩
  chainTweak := ⟨Sum.inl, Sum.inl_injective⟩
  treeTweak := ⟨Sum.inr, Sum.inr_injective⟩
  chain_ne_tree := fun c t => Sum.inl_ne_inr (a := c) (b := t)

/-- The Winternitz word length for two payload digits of width two. -/
abbrev winternitzLength : ℕ := 2 + Winternitz.checksumWidth 2 2

/-- A Winternitz instance at height `h` whose message hash returns one of two payloads. -/
@[expose] def winternitzParameters (h : ℕ) :
    Winternitz.Parameters Unit PUnit Bool (Fin (2 ^ h)) PUnit 2 2 where
  thf := {
    seedGen := pure ()
    eval := fun _ _ (_, r) => if r then oneOne else oneTwo
  }
  epochToTweak := fun _ => PUnit.unit

/-- GXMSS at height `h` over the Winternitz instance, with `K` retries. -/
abbrev winternitzScheme (h K : ℕ) :=
  scheme (hash h 2 winternitzLength) (Winternitz.encoding (winternitzParameters h)) K

/-- For every positive retry budget, every generated key signs and verifies with mass one. -/
theorem winternitz_successMass_eq_one (h K : ℕ) (hK : K ≠ 0)
    (ks : PublicKey Unit Bool × SecretKey Unit Bool h winternitzLength)
    (hks : (winternitzScheme h K).Generated ProbCompRuntime.probComp ks) (ep : Fin (2 ^ h)) :
    (winternitzScheme h K).successMass ProbCompRuntime.probComp ks ep PUnit.unit = 1 := by
  have hc := completePerKey_winternitz (hash h 2 winternitzLength) (winternitzParameters h) K
  rw [zero_pow hK] at hc
  exact (SyncSignatureAlg.completePerKey_zero_iff _ _).1 hc ks hks ep PUnit.unit

/-- At one retry, key generation, signing and verification together succeed with mass one. -/
theorem winternitz_complete_one (h : ℕ) :
    (winternitzScheme h 1).Complete ProbCompRuntime.probComp 0 := by
  simpa using complete_winternitz (hash h 2 winternitzLength) (winternitzParameters h) 1

/-- With zero retries no generated key is complete, so `0 ^ K` cannot be replaced by `0`. -/
theorem winternitz_not_completePerKey_zero_retries (h : ℕ) :
    ¬ (winternitzScheme h 0).CompletePerKey ProbCompRuntime.probComp 0 := by
  intro hc
  obtain ⟨ks, hks⟩ := support_nonempty (keygen (hash h 2 winternitzLength))
  have hgen := ((winternitzScheme h 0).generated_probComp_iff_mem_support ks).2 hks
  have hle := hc ks hgen 0 PUnit.unit
  rw [successMass_eq_one_sub_pow _ _ 0 ks
    (consistent_of_mem_support_keygen _ ks hks)] at hle
  simp at hle

/-- The identity message hash of `identityTargetParameters`, with epochs `Fin (2 ^ h)`. -/
@[expose] def targetParameters (h : ℕ) :
    TargetSum.Parameters PUnit PUnit (Codeword 2 (2 ^ 2)) (Fin (2 ^ h)) PUnit 2 2 3 where
  thf := identityTargetParameters.thf
  epochToTweak := fun _ => PUnit.unit

/-- Twelve of the sixteen words of two radix-four digits miss digit sum three. -/
theorem uniformRejectionMass_two_two_three :
    TargetSum.uniformRejectionMass 2 2 3 = 3 / 4 := by
  have hc : TargetSum.coefficient 2 2 3 = 4 := by
    rw [TargetSum.coefficient_eq_acceptedCount]
    decide
  rw [TargetSum.uniformRejectionMass, hc]
  have h16 : (((2 ^ (2 * 2) : ℕ)) : ℝ≥0∞) = 4 * 4 := by norm_num
  have hx : ((4 : ℕ) : ℝ≥0∞) * (((2 ^ (2 * 2) : ℕ)) : ℝ≥0∞)⁻¹ = 1 / 4 := by
    rw [h16, ENNReal.mul_inv (by simp) (by simp), ← mul_assoc, Nat.cast_ofNat,
      ENNReal.mul_inv_cancel (by simp) (by simp), one_mul, one_div]
  rw [hx]
  refine ENNReal.sub_eq_of_eq_add (by simp) ?_
  rw [ENNReal.div_add_div_same, show (3 : ℝ≥0∞) + 1 = 4 by norm_num,
    ENNReal.div_self (by simp) (by simp)]

/-- With an exactly uniform message hash, signing with `K` retries fails with probability at most
`(3 / 4) ^ K` for every generated key. -/
theorem targetSum_completePerKey (h K : ℕ) :
    (scheme (hash h 2 2) (TargetSum.encoding (targetParameters h)) K).CompletePerKey
      ProbCompRuntime.probComp ((3 / 4) ^ K) := by
  simpa [uniformRejectionMass_two_two_three] using
    completePerKey_targetSum (hash h 2 2) (targetParameters h) K 0 identity_epsilonUniform_zero

/-- The joint experiment fails with probability at most `(3 / 4) ^ K`. -/
theorem targetSum_complete (h K : ℕ) :
    (scheme (hash h 2 2) (TargetSum.encoding (targetParameters h)) K).Complete
      ProbCompRuntime.probComp ((3 / 4) ^ K) := by
  simpa [uniformRejectionMass_two_two_three] using
    complete_targetSum (hash h 2 2) (targetParameters h) K 0 identity_epsilonUniform_zero

end GXMSS.EncodingCompletenessTest
