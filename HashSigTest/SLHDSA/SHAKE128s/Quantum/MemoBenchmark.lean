/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import HashSig.SLHDSA.SHAKE128s.Quantum.Memo.SigningFrameDomain
public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.Wire
public import HashSig.SLHDSA.SHAKE128s.Statement.Theorems.QuantumStrongUnforgeability
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.OpenExperiment
import all HashSig.SLHDSA.SHAKE128s.Quantum.Memo.SigningFrameDomain

/-!
# SHAKE-128s QROM benchmark regressions

Numerical checks for the separate and joint comparisons and an invocation of the
production strong-unforgeability theorem at the benchmark caps.
-/

public section

open Quantum
open scoped ENNReal

namespace SLHDSA.SHAKE128s.CanonicalOverlay

private theorem memo_root_budget_lt_at_benchmark {p : ℝ≥0∞} {q s : ℕ}
    (hp : p ≤ 15 / 16 / 2 ^ 28) (hq : q ≤ 2 ^ 48) (hs : s ≤ 2 ^ 64) :
    (((p + (↑s + 1) / 2 ^ 128) ^ (2⁻¹ : ℝ) + 2 * (q : ℝ≥0∞) / 2 ^ 64) +
      wireHiddenRootCharge q) ^ (2 : ℕ) + (1 / 2 ^ 128 + 1 / 2 ^ 165) < 1 / 2 ^ 26 := by
  have hd : ((q : ℝ≥0∞) * (q / 2 ^ 128)) ≤ (1 / 2 ^ 16 : ℝ≥0∞) ^ 2 := by
    calc
      _ ≤ ((2 ^ 48 : ℕ) : ℝ≥0∞) * (((2 ^ 48 : ℕ) : ℝ≥0∞) / 2 ^ 128) := by
        gcongr
      _ = _ := by
        apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
        norm_num
  have ht : (3929 : ℝ≥0∞) / 2 ^ 128 ≤ (63 / 2 ^ 64 : ℝ≥0∞) ^ 2 := by
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    norm_num
  have hs' : (s : ℝ≥0∞) ≤ ((2 ^ 64 : ℕ) : ℝ≥0∞) := by exact_mod_cast hs
  have hp' : p + (↑s + 1) / 2 ^ 128 ≤ (63 / 64 / 2 ^ 14 : ℝ≥0∞) ^ 2 := by
    calc
      _ ≤ 15 / 16 / 2 ^ 28 + (((2 ^ 64 : ℕ) : ℝ≥0∞) + 1) / 2 ^ 128 := by gcongr
      _ ≤ _ := by
        apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
        rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
        norm_num
  have hroot {a b : ℝ≥0∞} (h : a ≤ b ^ (2 : ℕ)) : a ^ (2⁻¹ : ℝ) ≤ b := by
    have hb := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 2⁻¹)
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul] at hb
    norm_num at hb
    simpa only [one_div] using hb
  have hmemo : 2 * (q : ℝ≥0∞) / 2 ^ 64 ≤ (1 / 2 ^ 15 : ℝ≥0∞) := by
    calc
      _ ≤ 2 * ((2 ^ 48 : ℕ) : ℝ≥0∞) / 2 ^ 64 := by gcongr
      _ = _ := by
        apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
        norm_num
  unfold wireHiddenRootCharge
  calc
    _ ≤ (63 / 64 / 2 ^ 14 + 1 / 2 ^ 15 + (2 * (1 / 2 ^ 16) + 63 / 2 ^ 64) : ℝ≥0∞) ^
          (2 : ℕ) + (1 / 2 ^ 128 + 1 / 2 ^ 165) := by
      exact add_le_add (pow_le_pow_left' (add_le_add (add_le_add (hroot hp') hmemo)
        (add_le_add (mul_le_mul le_rfl (hroot hd) bot_le bot_le) (hroot ht))) 2) le_rfl
    _ < _ := by
      apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
      repeat first
      | rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
      | rw [ENNReal.toReal_pow]
      norm_num

/-- The stock comparison and its covered memo domain give the conditional benchmark bound. -/
theorem coveredAdvantage_lt_at_benchmark {B : ℕ} {E : QReg}
    (a : QuantumGame.Adversary B E (PublicKeyCore FIPS205.core)) {q s : ℕ}
    (cap : ∀ pk, (a.main pk).Within q s) (hq : q ≤ 2 ^ 48) (hs : s ≤ 2 ^ 64)
    (hp : meanPrefixSeparatedIndependentMemoWireWinMass a (signingFrameDomain a) ≤
      15 / 16 / 2 ^ 28) :
    QuantumGame.advantage a < (1 : ℝ≥0∞) / 2 ^ 26 := by
  refine (advantage_le_coveredPrefixSeparatedIndependentMemoWireWinMass a q s cap).trans_lt ?_
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using memo_root_budget_lt_at_benchmark hp hq hs

/-- A bound of 2⁻²⁹ + 2⁻³³ on full-verifier wins without an unopened match
suffices for the conditional benchmark. -/
theorem coveredAdvantage_lt_of_fullVerifierNoHit_bound {B : ℕ} {E : QReg}
    (a : QuantumGame.Adversary B E (PublicKeyCore FIPS205.core)) {q s : ℕ}
    (cap : ∀ pk, (a.main pk).Within q s) (hq : q ≤ 2 ^ 48) (hs : s ≤ 2 ^ 64)
    (hp : meanPrefixSeparatedFullVerifierNoHitWinMass a (signingFrameDomain a) ≤
      1 / 2 ^ 29 + 1 / 2 ^ 33) :
    QuantumGame.advantage a < (1 : ℝ≥0∞) / 2 ^ 26 := by
  apply coveredAdvantage_lt_at_benchmark a cap hq hs
  refine (meanPrefixSeparatedIndependentMemoWireWinMass_le_fullVerifierNoHit a
    (signingFrameDomain a)).trans ((add_le_add hp le_rfl).trans ?_)
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  repeat rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num

private theorem joint_lt_of_rootBudget {B : ℕ} {E : QReg}
    (a : QuantumGame.Adversary B E (PublicKeyCore FIPS205.core)) {q s : ℕ}
    (cap : ∀ pk, (a.main pk).Within q s) (hq : q ≤ 2 ^ 48) (hs : s ≤ 2 ^ 64)
    (D : Finset Bytes) (canonical : canonicalDomain ⊆ D)
    (wire : QuantumGame.analysisDomain FIPS205.scheme a ⊆ D) {p r target : ℝ≥0∞}
    (hp : meanPrefixSeparatedFullVerifierNoHitWinMass a D ≤ p)
    (hr : p + 3929 / 2 ^ 128 + (((2 ^ 64 : ℕ) : ℝ≥0∞) + 1) / 2 ^ 128 ≤ r ^ (2 : ℕ))
    (ht : (r + 1 / 2 ^ 15) ^ (2 : ℕ) + (1 / 2 ^ 128 + 1 / 2 ^ 165) < target) :
    QuantumGame.advantage a < target := by
  apply (advantage_le_jointFullVerifierNoHitWinMass a D canonical wire q s cap).trans_lt
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  apply lt_of_le_of_lt _ ht
  apply add_le_add _ le_rfl
  apply pow_le_pow_left' _ 2
  apply add_le_add
  · have h := (add_le_add (add_le_add hp le_rfl)
        (show ((s : ℝ≥0∞) + 1) / 2 ^ 128 ≤ (((2 ^ 64 : ℕ) : ℝ≥0∞) + 1) / 2 ^ 128 by
          gcongr)).trans hr
    have root := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 2⁻¹)
    refine root.trans_eq ?_
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  · calc
      _ ≤ 2 * ((2 ^ 48 : ℕ) : ℝ≥0∞) / 2 ^ 64 := by gcongr
      _ = _ := by
        apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
        norm_num

/-- A residual full-verifier mass at most `2⁻²⁷` suffices for the `2⁻²⁶` benchmark. -/
theorem coveredJointAdvantage_lt_at_benchmark {B : ℕ} {E : QReg}
    (a : QuantumGame.Adversary B E (PublicKeyCore FIPS205.core)) {q s : ℕ}
    (cap : ∀ pk, (a.main pk).Within q s) (hq : q ≤ 2 ^ 48) (hs : s ≤ 2 ^ 64)
    (hp : meanPrefixSeparatedFullVerifierNoHitWinMass a (signingFrameDomain a) ≤ 1 / 2 ^ 27) :
    QuantumGame.advantage a < (1 : ℝ≥0∞) / 2 ^ 26 := by
  apply joint_lt_of_rootBudget a cap hq hs (signingFrameDomain a)
    (Finset.subset_union_left.trans Finset.subset_union_left)
    (Finset.subset_union_right.trans Finset.subset_union_left) (r := 23 / 8 / 2 ^ 15) hp
  · apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    repeat rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num
  · apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
    repeat first
    | rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    | rw [ENNReal.toReal_pow]
    norm_num

private theorem jointAdvantage_lt_of_component_targets {B : ℕ} {E : QReg}
    (a : QuantumGame.Adversary B E (PublicKeyCore FIPS205.core)) {q s : ℕ}
    (cap : ∀ pk, (a.main pk).Within q s) (hq : q ≤ 2 ^ 48) (hs : s ≤ 2 ^ 64)
    (D : Finset Bytes) (canonical : canonicalDomain ⊆ D)
    (wire : QuantumGame.analysisDomain FIPS205.scheme a ⊆ D)
    (hp : meanPrefixSeparatedFullVerifierNoHitWinMass a D ≤ 1 / 2 ^ 29 + 1 / 2 ^ 33) :
    QuantumGame.advantage a < (1 : ℝ≥0∞) / 2 ^ 27 := by
  apply joint_lt_of_rootBudget a cap hq hs D canonical wire (r := 3 / 2 / 2 ^ 15) hp
  · apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    repeat rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num
  · apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
    repeat first
    | rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    | rw [ENNReal.toReal_pow]
    norm_num

/-- At the proposed structural and FORS budgets the joint comparison reaches `2⁻²⁷`. -/
theorem coveredJointAdvantage_lt_of_component_targets {B : ℕ} {E : QReg}
    (a : QuantumGame.Adversary B E (PublicKeyCore FIPS205.core)) {q s : ℕ}
    (cap : ∀ pk, (a.main pk).Within q s) (hq : q ≤ 2 ^ 48) (hs : s ≤ 2 ^ 64)
    (hp : meanPrefixSeparatedFullVerifierNoHitWinMass a (signingFrameDomain a) ≤
      1 / 2 ^ 29 + 1 / 2 ^ 33) :
    QuantumGame.advantage a < (1 : ℝ≥0∞) / 2 ^ 27 :=
  jointAdvantage_lt_of_component_targets a cap hq hs (signingFrameDomain a)
    (Finset.subset_union_left.trans Finset.subset_union_left)
    (Finset.subset_union_right.trans Finset.subset_union_left) hp

private theorem verifierTargetHitMass_le_at_benchmark {B : ℕ} {E : QReg}
    (a : QuantumGame.Adversary B E (PublicKeyCore FIPS205.core)) {q s : ℕ}
    (cap : ∀ pk, (a.main pk).Within q s) (hq : q ≤ 2 ^ 48)
    (D : Finset Bytes) (canonical : canonicalDomain ⊆ D) :
    meanPrefixSeparatedVerifierTargetHitMass a D ≤ 33 / 2 ^ 35 := by
  refine (meanPrefixSeparatedVerifierTargetHitMass_le a D canonical q s cap).trans ?_
  have verifier : (3929 : ℝ≥0∞) / 2 ^ 128 ≤ (63 / 2 ^ 64 : ℝ≥0∞) ^ (2 : ℕ) := by
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    norm_num
  have root : ((3929 : ℝ≥0∞) / 2 ^ 128) ^ (2⁻¹ : ℝ) ≤ 63 / 2 ^ 64 := by
    refine (ENNReal.rpow_le_rpow verifier (by norm_num : (0 : ℝ) ≤ 2⁻¹)).trans_eq ?_
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  calc
    _ ≤ (63 / 2 ^ 64 + 2 * ((2 ^ 48 : ℕ) : ℝ≥0∞) / 2 ^ 64) ^ (2 : ℕ) := by
      apply pow_le_pow_left' (add_le_add root ?_) 2
      gcongr
    _ ≤ _ := by
      apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
      rw [ENNReal.toReal_pow, ENNReal.toReal_add (by finiteness) (by finiteness)]
      norm_num

private theorem jointAdvantage_lt_of_freshCoveredDigest_bound {B : ℕ} {E : QReg}
    (a : QuantumGame.Adversary B E (PublicKeyCore FIPS205.core)) {q s : ℕ}
    (cap : ∀ pk, (a.main pk).Within q s) (hq : q ≤ 2 ^ 48) (hs : s ≤ 2 ^ 64)
    (D : Finset Bytes) (canonical : canonicalDomain ⊆ D)
    (wire : QuantumGame.analysisDomain FIPS205.scheme a ⊆ D)
    (coverage : meanPrefixSeparatedFreshCoveredDigestMass a D ≤ 1 / 2 ^ 33) :
    QuantumGame.advantage a < (1 : ℝ≥0∞) / 2 ^ 27 := by
  apply jointAdvantage_lt_of_component_targets a cap hq hs D canonical wire
  have split := meanPrefixSeparatedFullVerifierNoHitWinMass_le_targetHit_add_freshCovered a D
  refine split.trans (add_le_add ?_ coverage)
  refine (verifierTargetHitMass_le_at_benchmark a cap hq D canonical).trans ?_
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  norm_num

/-- At the benchmark budgets, fresh covered-digest mass at most `2⁻³³`
suffices for stock strong-forgery advantage below `2⁻²⁷`. -/
theorem coveredJointAdvantage_lt_of_freshCoveredDigest_bound {B : ℕ} {E : QReg}
    (a : QuantumGame.Adversary B E (PublicKeyCore FIPS205.core)) {q s : ℕ}
    (cap : ∀ pk, (a.main pk).Within q s) (hq : q ≤ 2 ^ 48) (hs : s ≤ 2 ^ 64)
    (coverage : meanPrefixSeparatedFreshCoveredDigestMass a (signingFrameDomain a) ≤
      1 / 2 ^ 33) :
    QuantumGame.advantage a < (1 : ℝ≥0∞) / 2 ^ 27 :=
  jointAdvantage_lt_of_freshCoveredDigest_bound a cap hq hs (signingFrameDomain a)
    (Finset.subset_union_left.trans Finset.subset_union_left)
    (Finset.subset_union_right.trans Finset.subset_union_left) coverage

/-- The conditional benchmark also applies on the domain containing every observed
forgery digest address. -/
theorem forgeryFrameAdvantage_lt_of_freshCoveredDigest_bound {B : ℕ} {E : QReg}
    (a : QuantumGame.Adversary B E (PublicKeyCore FIPS205.core)) {q s : ℕ}
    (cap : ∀ pk, (a.main pk).Within q s) (hq : q ≤ 2 ^ 48) (hs : s ≤ 2 ^ 64)
    (coverage : meanPrefixSeparatedFreshCoveredDigestMass a (forgeryFrameDomain a) ≤ 1 / 2 ^ 33) :
    QuantumGame.advantage a < (1 : ℝ≥0∞) / 2 ^ 27 :=
  jointAdvantage_lt_of_freshCoveredDigest_bound a cap hq hs (forgeryFrameDomain a)
    (canonicalDomain_subset_forgeryFrameDomain a) (analysisDomain_subset_forgeryFrameDomain a)
    coverage

/-- At the benchmark caps, bounding the compiled compressed experiment suffices
for the stock strong-forgery claim. -/
theorem forgeryFrameAdvantage_lt_of_compressed_bound {B : ℕ} {E : QReg}
    (a : QuantumGame.Adversary B E (PublicKeyCore FIPS205.core)) {q s : ℕ}
    (cap : ∀ pk, (a.main pk).Within q s) (hq : q ≤ 2 ^ 48) (hs : s ≤ 2 ^ 64)
    (coverage : compressedFreshCoveredDigestMass a ≤ 1 / 2 ^ 33) :
    QuantumGame.advantage a < (1 : ℝ≥0∞) / 2 ^ 27 :=
  forgeryFrameAdvantage_lt_of_freshCoveredDigest_bound a cap hq hs
    ((meanPrefixSeparatedFreshCoveredDigestMass_eq_compressed a).le.trans coverage)

/-- A bound on the game that samples each signing nonce at first use suffices for
the stock benchmark, for every finite direct-query window. -/
theorem forgeryFrameAdvantage_lt_of_deferred_bound {B : ℕ} {E : QReg}
    (a : QuantumGame.Adversary B E (PublicKeyCore FIPS205.core)) {q s : ℕ}
    (cap : ∀ pk, (a.main pk).Within q s) (hq : q ≤ 2 ^ 48) (hs : s ≤ 2 ^ 64)
    (coverage : deferredFreshCoveredDigestMass a ≤ 1 / 2 ^ 33) :
    QuantumGame.advantage a < (1 : ℝ≥0∞) / 2 ^ 27 :=
  forgeryFrameAdvantage_lt_of_freshCoveredDigest_bound a cap hq hs
    ((meanPrefixSeparatedFreshCoveredDigestMass_eq_deferred a).le.trans coverage)

/-- The structural search bound leaves a fresh-coverage allowance of at least
`2⁻²⁹` for the stock `2⁻²⁷` benchmark. -/
theorem forgeryFrameAdvantage_lt_of_deferred_bound_le_two_pow_neg_29 {B : ℕ} {E : QReg}
    (a : QuantumGame.Adversary B E (PublicKeyCore FIPS205.core)) {q s : ℕ}
    (cap : ∀ pk, (a.main pk).Within q s) (hq : q ≤ 2 ^ 48) (hs : s ≤ 2 ^ 64)
    (coverage : deferredFreshCoveredDigestMass a ≤ 1 / 2 ^ 29) :
    QuantumGame.advantage a < (1 : ℝ≥0∞) / 2 ^ 27 := by
  let D := forgeryFrameDomain a
  have canonical : canonicalDomain ⊆ D := canonicalDomain_subset_forgeryFrameDomain a
  have wire : QuantumGame.analysisDomain FIPS205.scheme a ⊆ D :=
    analysisDomain_subset_forgeryFrameDomain a
  have hp : meanPrefixSeparatedFullVerifierNoHitWinMass a D ≤ 33 / 2 ^ 35 + 1 / 2 ^ 29 :=
    (meanPrefixSeparatedFullVerifierNoHitWinMass_le_targetHit_add_freshCovered a D).trans
      (add_le_add (verifierTargetHitMass_le_at_benchmark a cap hq D canonical)
        ((meanPrefixSeparatedFreshCoveredDigestMass_eq_deferred a).le.trans coverage))
  apply joint_lt_of_rootBudget a cap hq hs D canonical wire (r := 7 / 4 / 2 ^ 15) hp
  · apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    repeat rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num
  · apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
    repeat first
    | rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    | rw [ENNReal.toReal_pow]
    norm_num

example {B : ℕ} {E : QReg} (a : QuantumGame.Adversary B E (PublicKeyCore FIPS205.core))
    (cap : ∀ pk, (a.main pk).Within (2 ^ 48) (2 ^ 64)) :
    QuantumGame.advantage a < (1 : ℝ≥0∞) / 2 ^ 27 :=
  advantage_lt_at_loadGuard_benchmark a cap le_rfl le_rfl

end SLHDSA.SHAKE128s.CanonicalOverlay
