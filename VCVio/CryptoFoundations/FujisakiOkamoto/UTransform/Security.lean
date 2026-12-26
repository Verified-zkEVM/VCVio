/-
Copyright (c) 2026 Skas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skas
-/

module

public import VCVio.CryptoFoundations.FujisakiOkamoto.UTransform.HopChallenge
public import VCVio.CryptoFoundations.FujisakiOkamoto.UTransform.HopPrf

/-!
# IND-CCA security of the implicit-rejection U-transform

This file proves the random-oracle IND-CCA bound for
`UTransform pke (fun m _ => m) (implicitRejection prf)`. It is a variant of `U^⊥̸_m`, HHK17's
message-only implicit-rejection transform (Section 3.2.3, Figure 15), adapted in two ways:

* a rejected ciphertext `c` gets the key `prf.eval kPrf c` of a separately keyed PRF, where
  HHK17 uses the random oracle `H(s, c)` with a secret seed `s`;
* the underlying scheme is the T transform of `pke`, so the bound is in its OW-PCVA advantage.
  HHK17, Theorem 3.6, instead assumes a deterministic, rigid scheme and reduces to OW-CPA. The
  T transform is rigid by its re-encryption check.

HHK17, Theorem 3.4, proves the analogous bound for `U^⊥̸`, whose key is `H(m, c)`, from OW-PCA.
The bound here also has the decryption-error parameter `δ` and a counting term for pre-challenge
decapsulation queries. No running-time statement is proved for the reductions.

The proof runs through two hops over the named intermediate games of
`UTransform/Reductions.lean`:

* `hop_prf` replaces the PRF fallback key `prf.eval kPrf c` by a lazy random function on
  ciphertexts; its reduction is `prfReduction`.
* `hop_joint` replaces, in one until-bad coupling, the secret-key decapsulation by a
  secret-key-free table indexed by ciphertexts and the challenge key by a fresh uniform key. The
  games differ only on three events. A touched message decrypts incorrectly (paid by `δ` once per
  touch). A valid decapsulation returns the key of the challenge message, which only a
  pre-challenge query can do (cost `qD₁ / |M|`). With no touched failure, the challenge message is
  queried to the key oracle (paid by `owPcaReduction`).

The main theorem `IND_CCA_Advantage_le` is assembled from these hops by the triangle inequality.

## References

* [HHK17] D. Hofheinz, K. Hövelmanns, E. Kiltz, *A Modular Analysis of the Fujisaki-Okamoto
  Transformation*, TCC 2017, [ePrint 2017/604](https://eprint.iacr.org/2017/604), November 2, 2021
  revision: Section 3.2.3, Theorem 3.4 and Theorem 3.6.
-/

public section

open OracleComp OracleSpec ENNReal
open KEMScheme PRFScheme

namespace FujisakiOkamoto.UTransformSecurity

variable {M PK SK R C KPRF K : Type}
  [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K]
  {pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C} {prf : PRFScheme KPRF C K}

/-- **IND-CCA bound for the implicit-rejection U-transform in the random oracle model.** For every
adversary with phase-split query budgets, the IND-CCA bias of `uKEM pke prf` is at most
`2 * prfAdvantage (prfReduction adv)`, plus `2 * N * δ` with `N = qH₁ + qH₂ + qD₁ + qD₂ + 1`
touches, plus `2 * qD₁ / |M|`, plus `2 * OW_PCVA_Advantage (owPcaReduction adv)`. Every term names
its reduction, and the bound uses the `boolBias` normalization of `IND_CCA_Advantage`. -/
theorem IND_CCA_Advantage_le [Fintype M] {δ : ℝ≥0∞} (hδ : pke.deltaCorrect δ)
    (adv : IND_CCA_Adversary (uKEM pke prf)) {qH₁ qD₁ qH₂ qD₂ : ℕ}
    (hq : IND_CCA_MakesAtMostQueries adv qH₁ qD₁ qH₂ qD₂) :
    IND_CCA_Advantage UTransform.runtime adv ≤
      2 * prf.prfAdvantage (prfReduction adv) +
      2 * (((qH₁ + qH₂ + qD₁ + qD₂ + 1 : ℕ) : ℝ≥0∞) * δ) +
      2 * ((qD₁ : ℝ≥0∞) / (Fintype.card M : ℝ≥0∞)) +
      2 * OW_PCVA_Advantage TTransform.runtime (owPcaReduction adv) := by
  have h1 := hop_prf adv
  have h2 := hop_joint hδ adv hq
  rw [freshKeyBias_eq_zero, zero_add] at h2
  calc IND_CCA_Advantage UTransform.runtime adv
      ≤ fallbackLazyBias adv + 2 * prf.prfAdvantage (prfReduction adv) := h1
    _ ≤ (2 * (((qH₁ + qH₂ + qD₁ + qD₂ + 1 : ℕ) : ℝ≥0∞) * δ) +
          2 * ((qD₁ : ℝ≥0∞) / (Fintype.card M : ℝ≥0∞)) +
          2 * OW_PCVA_Advantage TTransform.runtime (owPcaReduction adv)) +
          2 * prf.prfAdvantage (prfReduction adv) := add_le_add h2 le_rfl
    _ = _ := by ring

end FujisakiOkamoto.UTransformSecurity

end
