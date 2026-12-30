/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.OracleComp.QueryTracking.RandomOracle.DependentTable
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# Answers drawn on first use, against a table drawn in advance

The keys have different laws, and one is not uniform. A repeated read returns the same answer, and
a prefilled cache takes precedence over the table. For a table whose cells are all the same coin,
the output laws of the two runs differ, so the hypothesis on the table cannot be dropped.
-/

public section

open OracleComp OracleSpec MeasureTheory

namespace VCVioTest.DependentTable

/-- Run a program with the answers of `draw`, each drawn on first use. -/
abbrev lazyRun (draw : Bool → ProbComp Bool) (c : (Bool →ₒ Bool).QueryCache)
    (A : OracleComp (unifSpec + (Bool →ₒ Bool)) Bool) : ProbComp Bool :=
  (simulateQ (unifFwdImpl (Bool →ₒ Bool) +
    (⟨draw⟩ : QueryImpl (Bool →ₒ Bool) ProbComp).withCaching) A).run' c

/-- Draw a table, then answer from it. -/
abbrev tableRun (table : ProbComp (Bool → Bool)) (c : (Bool →ₒ Bool).QueryCache)
    (A : OracleComp (unifSpec + (Bool →ₒ Bool)) Bool) : ProbComp Bool :=
  table >>= fun g => simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn (completeTable c g))) A

/-- Read two keys and combine the answers. -/
def readTwo (k l : Bool) (f : Bool → Bool → Bool) :
    OracleComp (unifSpec + (Bool →ₒ Bool)) Bool := do
  let a ← (unifSpec + (Bool →ₒ Bool)).query (.inr k)
  let b ← (unifSpec + (Bool →ₒ Bool)).query (.inr l)
  return f a b

/-- The key `true` answers `true` with probability `3/4`, and the key `false` always `false`. -/
def biased (k : Bool) : ProbComp Bool :=
  if k then (· != 0) <$> ($ᵗ (Fin 4)) else pure false

/-- Reading the biased key twice accepts with the probability of one draw, `3/4` and not `9/16`,
also when the table is drawn first. -/
example : Pr{let b ← tableRun (FinEnum.mPi biased) ∅ (readTwo true true (· && ·))}[b = true] =
    3 / 4 := by
  have h : lazyRun biased ∅ (readTwo true true (· && ·)) = (· != 0) <$> ($ᵗ (Fin 4)) := by
    simp [readTwo, biased]
  have hc : (Finset.univ.filter fun k : Fin 4 => (k != 0) = true).card = 3 := by decide
  rw [prEvent_eq_evalDist_singleton, tableRun,
    ← evalDist_simulateQ_withCaching_run'_eq_mPi biased _ ∅]
  change 𝒟[lazyRun biased ∅ (readTwo true true (· && ·))] {true} = _
  rw [h, ← prEvent_eq_evalDist_singleton, prEvent_map, SampleableType.prEvent_uniformSample, hc]
  simp

/-- A cached answer is returned in place of a drawn one, in both runs. -/
example : lazyRun (fun _ => pure true) ((∅ : (Bool →ₒ Bool).QueryCache).cacheQuery true false)
      (readTwo true false fun a b => !a && b) = pure true ∧
    𝒟[tableRun (FinEnum.mPi fun _ => pure true)
      ((∅ : (Bool →ₒ Bool).QueryCache).cacheQuery true false)
      (readTwo true false fun a b => !a && b)] = 𝒟[(pure true : ProbComp Bool)] := by
  have h : lazyRun (fun _ => pure true) ((∅ : (Bool →ₒ Bool).QueryCache).cacheQuery true false)
      (readTwo true false fun a b => !a && b) = pure true := by
    simp [readTwo]
  exact ⟨h, (evalDist_simulateQ_withCaching_run'_eq_mPi _ _ _).symm.trans (congrArg _ h)⟩

/-- Every cell is the same coin. -/
def constant : ProbComp (Bool → Bool) := (fun b _ => b) <$> ($ᵗ Bool)

/-- Each cell of `constant` is a fair coin, but two keys always agree. Coins drawn on first use
agree with probability one half. -/
example : 𝒟[lazyRun (fun _ => $ᵗ Bool) ∅ (readTwo true false (· == ·))] ≠
    𝒟[tableRun constant ∅ (readTwo true false (· == ·))] := by
  have hl : lazyRun (fun _ => $ᵗ Bool) ∅ (readTwo true false (· == ·)) =
      (fun x => x.1 == x.2) <$> ($ᵗ (Bool × Bool)) := by
    simp [readTwo, SampleableType.uniformSample_prod_eq_bind, map_eq_bind_pure_comp]
  have hId (b : Bool) : (liftM (m := Id) b : ProbComp Bool) = pure b := rfl
  have ht : tableRun constant ∅ (readTwo true false (· == ·)) = (fun _ => true) <$> ($ᵗ Bool) := by
    simp [readTwo, constant, unifFwdAnswerImpl, completeTable_empty, hId, map_eq_bind_pure_comp]
  have hc : (Finset.univ.filter fun x : Bool × Bool => (x.1 == x.2) = true).card = 2 := by decide
  intro h
  have := congrArg (fun μ => (μ {true}).toReal) h
  simp only [← prEvent_eq_evalDist_singleton, hl, ht, prEvent_map,
    SampleableType.prEvent_uniformSample, hc] at this
  norm_num at this

end VCVioTest.DependentTable
