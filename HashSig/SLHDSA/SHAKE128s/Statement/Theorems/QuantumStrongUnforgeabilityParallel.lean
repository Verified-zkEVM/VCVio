/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.ForgeryCertificate

/-!
# Parallel quantum strong unforgeability of SLH-DSA-SHAKE-128s

In `publicForgery`, FIPS key generation, signing, direct queries and verification share one
ideal hash table. Signing is deterministic and uses pure mode. A win requires an accepted
message and signature pair absent from the signing log. The adversary may interleave coherent
batches with adaptive classical signing.
Its direct inputs fit a finite byte window. Honest algorithms may query outside that window.

For every public key, `slhDsa_qrom_sufCma_parallel_le` requires a per-batch width cap `P`,
a direct round cap `d`, a total direct evaluation cap `Q` and a signing cap `s ≤ 2^64`.
A batch costs one round and one evaluation per lane. The signing cap counts all attempts,
including repeats and failures. Width enters the estimate through `min Q (P * d)`.
The proof uses a real parameter `0 < κ ≤ 1` and a natural clock offset `m`
with `m + d ≤ 5183219916972321704`.

[The numerical certificates](../../Quantum/Parallel/ForgeryCertificate.lean)
give these strict limits at up to `2^64` signing attempts.

| Evaluations | Rounds | Forgery probability below |
|---|---|---|
| 2^40 | 2^16 | 1.964903 × 10⁻¹⁸ |
| 2^64 | 2^32 | 5.334338 × 10⁻⁹ |
| 2^64 | 2^40 | 1.365265 × 10⁻⁶ |
| 2^72 | 2^40 | 0.0003495203 |
| 2^80 | 2^40 | 0.09026527 |

[The serial embedding](../../Quantum/Parallel/SerialAdvantage.lean) preserves advantage
by `advantage_eq_publicForgery`. The theorem concerns one key and an ideal hash.
It provides no bound for concrete SHAKE, direct permutation access or multiple keys.
-/

public section
open Quantum
open scoped ENNReal
namespace SLHDSA.SHAKE128s
open CanonicalOverlay CanonicalOverlay.Wire QuantumComp RandomizerGate

variable {B : ℕ} {A : QReg}

/-- A width cap and a round cap imply a point cap, including on empty rounds. -/
theorem points_le_width_mul_depth (x : Program B A) {P d : ℕ}
    (width : x.IsQueryChargeBound (widthExcess P) 0)
    (depth : x.IsQueryChargeBound rounds d) :
    x.IsQueryChargeBound points (P * d) := by
  induction x using QuantumComp.inductionOn generalizing d with
  | pure A y => exact isQueryChargeBound_pure _ _ _
  | primBind A o next ih =>
    rw [isQueryChargeBound_primBind_iff] at width depth ⊢
    exact fun z => ih z (width z) (depth z)
  | queryBind A i E e next ih =>
    rw [isQueryChargeBound_queryBind_iff] at width depth ⊢
    have step : points i ≤ P * rounds i := by
      have h := width.1
      cases i with
      | inl k =>
        change k - P ≤ 0 at h
        change k ≤ P * 1
        omega
      | inr m => exact Nat.zero_le _
    refine ⟨step.trans (Nat.mul_le_mul_left P depth.1), fun z =>
      (ih z (by simpa using width.2 z) (depth.2 z)).mono ?_⟩
    rw [Nat.mul_sub]
    exact Nat.sub_le_sub_left step _

variable (p : PublicKey → Program B A) (initial : SubState A)

/-- Assume width at most `P`, at most `d` direct rounds, `Q` direct evaluations and `s ≤ 2^64`
signing attempts for every public key. Put `W = min Q (P * d)`. For `0 < κ ≤ 1` and `m + d ≤
5183219916972321704`, the single-key strong-forgery probability is at most `forgeryBound d W s
(adaptivePrice κ m d W)`. -/
theorem slhDsa_qrom_sufCma_parallel_le {P d Q s : ℕ}
    (width : ∀ pk, (p pk).IsQueryChargeBound (widthExcess P) 0)
    (depth : ∀ pk, (p pk).IsQueryChargeBound rounds d)
    (work : ∀ pk, (p pk).IsQueryChargeBound points Q)
    (sign : ∀ pk, (p pk).IsQueryChargeBound requests s)
    (cap : s ≤ 2 ^ 64) {κ : ℝ} (hκ : κ ∈ Set.Ioc 0 1)
    (m : ℕ) (hm : m + d ≤ 5183219916972321704) :
    publicForgery p initial (closeRandomizerDomain (jointDomain p)) ≤
      forgeryBound d (min Q (P * d)) s (adaptivePrice κ m d (min Q (P * d))) := by
  refine publicForgery_le_parallel p initial depth (fun pk => ?_) sign cap hκ m hm
  rcases le_total Q (P * d) with h | h
  · rw [min_eq_left h]
    exact work pk
  rw [min_eq_right h]
  exact points_le_width_mul_depth (p pk) (width pk) (depth pk)

/-- With width and direct round count each at most `2^40` and at most `2^64` signing attempts, the
strong-forgery probability is below `0.09026527`. The two direct caps imply at most `2^80`
evaluations. -/
theorem slhDsa_qrom_sufCma_parallel_width40_depth40
    (width : ∀ pk, (p pk).IsQueryChargeBound (widthExcess (2 ^ 40)) 0)
    (depth : ∀ pk, (p pk).IsQueryChargeBound rounds (2 ^ 40))
    (sign : ∀ pk, (p pk).IsQueryChargeBound requests (2 ^ 64)) :
    publicForgery p initial (closeRandomizerDomain (jointDomain p)) < 9026527 / 10 ^ 8 := by
  refine publicForgery_work80_depth40 p initial depth (fun pk => ?_) sign
  exact (points_le_width_mul_depth (p pk) (width pk) (depth pk)).mono (by norm_num)

end SLHDSA.SHAKE128s
