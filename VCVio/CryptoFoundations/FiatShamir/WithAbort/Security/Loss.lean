/-
Copyright (c) 2026 Quang Dao, Oleksandr Vovkotrub. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Oleksandr Vovkotrub
-/

module

public import Mathlib.Data.Nat.Choose.Cast
public import VCVio.CryptoFoundations.FiatShamir.WithAbort.GhostBodies.Bodies
public import VCVio.CryptoFoundations.FiatShamir.QueryBounds
public import VCVio.ProgramLogic.Relational.SimulateQ
public import VCVio.OracleComp.SimSemantics.StateT.StateSeparating
public import VCVio.OracleComp.QueryTracking.RandomOracle.ProbeEps
public import VCVio.OracleComp.QueryTracking.RandomOracle.DeferredSampling

/-!
# EUF-CMA for Fiat-Shamir with aborts: Loss

For a signing loop with a finite cap, `cmaToNmaLossBounded` uses finite geometric sums.
At abort bound one these sums give a polynomial in the query budgets and the cap.
For an abort bound strictly below one, `cmaToNmaLoss` bounds the loss independently of the cap
(after Theorem 3, CRYPTO 2023).

Part of the CMA-to-NMA security development for the Fiat-Shamir-with-aborts
transform; `VCVio.CryptoFoundations.FiatShamir.WithAbort.Security` assembles
the headline `euf_cma_to_nma` and holds the overview docstring.
-/

public section

universe u v

open OracleComp OracleSpec
open scoped BigOperators ENNReal

variable {Stmt Wit Commit PrvState Chal Resp : Type} {rel : Stmt → Wit → Bool}

namespace FiatShamirWithAbort

section EUF_CMA

variable [DecidableEq Commit] [SampleableType Chal]
variable (ids : IdenSchemeWithAbort Stmt Wit Commit PrvState Chal Resp rel)
  (hr : GenerableRelation Stmt Wit rel)
  (M : Type) [DecidableEq M] (maxAttempts : ℕ)

/-- The classical ROM statistical loss of the Fiat-Shamir-with-aborts CMA-to-NMA
reduction (after Theorem 3, CRYPTO 2023), for a per-attempt HVZK simulator:

`L = 2·qS·(qH+1)·ε/(1-p) + qS·ε·(qS+1)/(2·(1-p)²) + qS·ζ_zk/(1-p) + δ`

where:
- `qS` / `qH`: signing-oracle / adversarial random-oracle query bounds;
- `ε`: per-key commitment-guessing probability bound (on good keys);
- `p`: per-key, per-attempt abort probability bound of the honest prover (on good keys);
- `ζ_zk`: total-variation error of the HVZK simulator for one signing **attempt**, over
  optional transcripts (`none` = abort), as in `IdenSchemeWithAbort.HVZK`;
- `δ`: probability that key generation falls outside the good-key event.

The first term pays for reprogramming collisions with adversarial hash queries (both in
the all-attempts-reprogram hybrid and in the accepted-only-reprogram hybrid, hence the
factor 2; the `qH + 1` accounts for the final verification query). The second term pays
for collisions among the signing oracle's own commitments. The third term glues the
per-attempt simulator across the restart loop, whose expected length is at most
`1/(1-p)` (see `measureTVDist_firstSome_le_geometric`, applied with the honest loop's abort
probability); a simulator for the accepted-transcript distribution itself (the paper's
acHVZK notion) would shave this `1/(1-p)` factor. -/
@[expose] noncomputable def cmaToNmaLoss (qS qH : ℕ) (ε p ζ_zk δ : ℝ) (_hp : p < 1) : ℝ :=
  2 * qS * (qH + 1) * ε / (1 - p) +
  qS * ε * (qS + 1) / (2 * (1 - p) ^ 2) +
  qS * ζ_zk / (1 - p) +
  δ

/-- The per-key part of `cmaToNmaLoss`: the statistical loss of the three signing-oracle
hybrid hops at a fixed good key pair. `cmaToNmaLoss` is this quantity plus the
key-regularity failure probability `δ`. -/
@[expose] noncomputable def perKeyLoss (qS qH : ℕ) (ε p ζ_zk : ℝ) : ℝ :=
  2 * qS * (qH + 1) * ε / (1 - p) +
  qS * ε * (qS + 1) / (2 * (1 - p) ^ 2) +
  qS * ζ_zk / (1 - p)

lemma cmaToNmaLoss_eq_perKeyLoss_add (qS qH : ℕ) (ε p ζ_zk δ : ℝ) (hp : p < 1) :
    cmaToNmaLoss qS qH ε p ζ_zk δ hp = perKeyLoss qS qH ε p ζ_zk + δ := rfl

/-- `cmaToNmaLoss` is monotone in the commitment-guessing bound `ε`, the simulator error `ζ_zk`
and the bad-key probability `δ`, so an upper bound on each may replace its exact value. -/
lemma cmaToNmaLoss_mono (qS qH : ℕ) {ε ε' p ζ_zk ζ_zk' δ δ' : ℝ} (hp : p < 1)
    (hε : ε ≤ ε') (hζ : ζ_zk ≤ ζ_zk') (hδ : δ ≤ δ') :
    cmaToNmaLoss qS qH ε p ζ_zk δ hp ≤ cmaToNmaLoss qS qH ε' p ζ_zk' δ' hp := by
  have h1 : 0 < 1 - p := sub_pos.2 hp
  unfold cmaToNmaLoss
  gcongr

/-- Statistical loss for at most `n` signing attempts per query. With
`Sₙ = ∑ j < n, p^j`, cache collisions during signing contribute a term in `Sₙ²` and the
per-attempt HVZK error contributes a term in `Sₙ`. Of the two hash-collision terms, one
uses `Sₙ₊₁` because the read-recording proof counts every signing query once in addition to
its rejected draws. -/
@[expose] noncomputable def cmaToNmaLossBounded (qS qH : ℕ) (ε p ζ_zk δ : ℝ) (n : ℕ) : ℝ :=
  let s := ∑ j ∈ Finset.range n, p ^ j
  let t := ∑ j ∈ Finset.range (n + 1), p ^ j
  qS * (qH + 1) * ε * (s + t) + qS * ε * (qS + 1) / 2 * s ^ 2 + qS * ζ_zk * s + δ

/-- At abort bound one the finite geometric sums count their terms. -/
lemma cmaToNmaLossBounded_one (qS qH : ℕ) (ε ζ_zk δ : ℝ) (n : ℕ) :
    cmaToNmaLossBounded qS qH ε 1 ζ_zk δ n =
      qS * (qH + 1) * ε * (2 * n + 1) + qS * ε * (qS + 1) / 2 * n ^ 2 +
        qS * ζ_zk * n + δ := by
  simp only [cmaToNmaLossBounded, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one, Nat.cast_add, Nat.cast_one]
  ring

/-- With perfect HVZK and abort bound one, the loss is the commitment-guessing bound times
a polynomial in the query budgets and signing cap, plus the bad-key probability bound. -/
lemma cmaToNmaLossBounded_one_zero (qS qH : ℕ) (ε δ : ℝ) (n : ℕ) :
    cmaToNmaLossBounded qS qH ε 1 0 δ n =
      (qS * (qH + 1) * (2 * n + 1) + qS * (qS + 1) / 2 * n ^ 2) * ε + δ := by
  rw [cmaToNmaLossBounded_one]
  ring

/-- Increasing the commitment, simulation, or bad-key error increases the capped loss. -/
lemma cmaToNmaLossBounded_mono (qS qH n : ℕ) {ε ε' p ζ_zk ζ_zk' δ δ' : ℝ} (hp₀ : 0 ≤ p)
    (hε : ε ≤ ε') (hζ : ζ_zk ≤ ζ_zk') (hδ : δ ≤ δ') :
    cmaToNmaLossBounded qS qH ε p ζ_zk δ n ≤ cmaToNmaLossBounded qS qH ε' p ζ_zk' δ' n := by
  have hs (k : ℕ) : 0 ≤ ∑ j ∈ Finset.range k, p ^ j :=
    Finset.sum_nonneg fun _ _ => pow_nonneg hp₀ _
  dsimp only [cmaToNmaLossBounded]
  gcongr <;> first | exact hs _ | exact add_nonneg (hs _) (hs _)

/-- A finite geometric sum for a nonnegative ratio below one is at most its infinite sum. -/
lemma sum_pow_range_le_inv_sub {p : ℝ} (hp₀ : 0 ≤ p) (hp : p < 1) (n : ℕ) :
    (∑ j ∈ Finset.range n, p ^ j) ≤ 1 / (1 - p) := by
  rw [le_div_iff₀ (sub_pos.mpr hp), geom_sum_mul_neg]
  exact sub_le_self _ (pow_nonneg hp₀ _)

/-- A strict per-attempt abort bound gives a cap-independent upper bound on the finite loss. -/
lemma cmaToNmaLossBounded_le_cmaToNmaLoss (qS qH n : ℕ) {ε p ζ_zk δ : ℝ}
    (hε : 0 ≤ ε) (hζ : 0 ≤ ζ_zk) (hp₀ : 0 ≤ p) (hp : p < 1) :
    cmaToNmaLossBounded qS qH ε p ζ_zk δ n ≤ cmaToNmaLoss qS qH ε p ζ_zk δ hp := by
  dsimp only [cmaToNmaLossBounded, cmaToNmaLoss]
  let u := 1 / (1 - p)
  calc
    _ ≤ qS * (qH + 1) * ε * (u + u) + qS * ε * (qS + 1) / 2 * u ^ 2 +
        qS * ζ_zk * u + δ := by
      gcongr <;> first | apply sum_pow_range_le_inv_sub hp₀ hp
                       | exact Finset.sum_nonneg fun _ _ => pow_nonneg hp₀ _
    _ = _ := by simp only [u, div_eq_mul_inv, mul_inv_rev, ← inv_pow]; ring

end EUF_CMA

end FiatShamirWithAbort
