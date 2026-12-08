/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Game
public import HashSig.SLHDSA.SHAKE128s.Statement.Game.CompleteBudget
import all HashSig.SLHDSA.SHAKE128s.Quantum.Game

/-!
# Source budgets in the quantum signature game

A bounded adaptive signing program assigns zero weight to outcomes outside its two budgets.
Each completed signing call extends the transcript by one entry, including rejected requests.
-/

public section

open OracleComp OracleSpec Quantum
open scoped ENNReal

namespace SLHDSA.SHAKE128s.QuantumGame

private theorem observe_zero {α : Type} (c : Cache) (p : OracleComp (Game.World FIPS205.Answer) α)
    (f : α → Cache → ℝ≥0∞) (hf : ∀ z ∈ support p, ∀ d, f z d = 0) : observe c p f = 0 := by
  apply tsum_prEvent_mul_of_const_on_support
  intro z hz
  exact hf _ (mem_support_of_mem_support_simulateQ_run _ _ _ hz) _

private theorem verifier_cost {α : Type} (p : OracleComp (Game.World FIPS205.Answer) α)
    {z : α × Game.Counts} (hz : z ∈ support (Game.countQueries
      (fun i => Game.Counts.single .verification (Game.hashCost i)) p)) :
    z.2 .hash = 0 ∧ z.2 .signing = 0 := by
  induction p using OracleComp.inductionOn generalizing z with
  | pure a =>
    rw [Game.countQueries_pure] at hz
    obtain rfl := eq_of_mem_support_pure _ hz
    exact ⟨rfl, rfl⟩
  | query_bind i k ih =>
    rw [Game.countQueries_query_bind] at hz
    obtain ⟨a, _, h⟩ := mem_support_bind_peel _ _ hz
    obtain ⟨last, hlast, heq⟩ := mem_support_bind_peel _ _ h
    obtain rfl := eq_of_mem_support_pure _ heq
    obtain ⟨h₁, h₂⟩ := ih a hlast
    simpa [Game.Counts.single] using And.intro h₁ h₂

/-- Any observation vanishing inside the remaining budgets and at the correct log length
has zero weight. The incoming counters and transcript may arise from an arbitrary prefix. -/
theorem Program.eval_zero_of_within {B : ℕ} {E PK SK : Type} [Fintype E] [DecidableEq E]
    (scheme : Game.ExternalScheme FIPS205.Answer PK SK) (keys : SK × PK) (kg : ℕ)
    (f : Result → ℝ≥0∞) (p : Program B E) {q s : ℕ} (bounds : p.Within q s)
    (c : Cache) (log : Game.SigningLog) (k : Game.Counts) (t : ℕ) (ρ : SubState (Workspace B E))
    (hf : ∀ z : Result, z.2 .hash ≤ k .hash + q → z.2 .sign ≤ k .signing + s →
      z.1.signed.length + k .signing = log.length + z.2 .sign → f z = 0) :
    p.eval scheme keys kg f c log k t ρ = 0 := by
  induction p generalizing c log k t ρ q s with
  | finish g =>
    apply observe_zero
    intro z hz d
    obtain ⟨hh, hs⟩ := verifier_cost _ (Game.mem_support_of_mem_support_countAllHashes _ hz)
    apply mul_eq_zero_of_right
    apply hf <;> simp [Game.sourceCounts, hh, hs]
  | block calls fits next ih =>
    obtain ⟨q', hq, s', hs, hhash, hsign, hk⟩ := bounds
    apply observe_zero
    intro z hz d
    obtain ⟨ha, hb, _, suffix, heq, hlen⟩ := Game.runPhase_bounds scheme keys.1 calls log
      hhash hsign (Game.mem_support_of_mem_support_countAllHashes _ hz)
    apply ih _ (hk _) d _ _ _ ρ
    intro y hy₁ hy₂ hy₃
    simp only [Pi.add_apply] at hy₁ hy₂ hy₃
    rw [heq, List.length_append, hlen] at hy₃
    apply hf <;> omega
  | hash next ih =>
    obtain ⟨hq, hk⟩ := bounds
    apply observe_zero
    intro H _ d
    apply ih hk
    intro y hy₁ hy₂ hy₃
    simp [Game.Counts.single] at hy₁ hy₂ hy₃
    apply hf <;> omega
  | act op next ih =>
    apply Finset.sum_eq_zero
    intro i _
    exact ih i (bounds i) c log k t _ hf

/-- In the complete shared-oracle game, violating either actual budget or the exact
signing-log length has probability zero. -/
theorem experiment_budget {B : ℕ} {E PK SK : Type} [Fintype E] [DecidableEq E]
    (scheme : Game.ExternalScheme FIPS205.Answer PK SK) (a : Adversary B E PK)
    {q s : ℕ} (h : ∀ pk, (a.main pk).Within q s) :
    experiment scheme a (fun z => if z.2 .hash ≤ q ∧ z.2 .sign ≤ s ∧
      z.1.signed.length = z.2 .sign then 0 else 1) = 0 := by
  apply observe_zero
  intro z _ c
  apply Program.eval_zero_of_within _ _ _ _ _ (h _)
  intro y hh hs he
  simp at hh hs he
  simp [hh, hs, he]

end SLHDSA.SHAKE128s.QuantumGame
