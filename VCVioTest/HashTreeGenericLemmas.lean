/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.OracleComp.QueryTracking.RandomOracle.AnnotatedRead
public import VCVio.OracleComp.QueryTracking.RandomOracle.AcceptedScan.Orbit
public import VCVio.OracleComp.QueryTracking.QueryBound.StepWeight
import VCVio.OracleComp.QueryTracking.RandomOracle.FreshKeys

/-!
# Generic lemmas for hash-tree proofs on toy instances

The examples exercise annotated reads, freshness and a retry loop. Two cost examples allow a
charge of two per counted query. The second uses an invariant on the handler state.
-/

public section

open OracleSpec OracleComp
open scoped ENNReal

namespace VCVioTest.HashTreeGenericLemmas

/-! ## Annotated reads with uniform sampling beside them -/

-- A sampler supplies finiteness. Callers need no enumeration of the answers.
example {Y : Type} [SampleableType Y] [DecidableEq Y]
    (oa : OracleComp (unifSpec + AnnotatedRead.annSpec (fun _ : Bool => Y)) Unit) :
    let run := (simulateQ (AnnotatedRead.annImpl (fun _ : Bool => Y) unifSpec
      (QueryImpl.ofLift unifSpec ProbComp)) oa).run (∅, false, 0)
    Pr{let z ← run}[z.2.2.1 = true] ≤ ∑' z, Pr{let u ← run}[u = z] * z.2.2.2 :=
  AnnotatedRead.prEvent_flag_le_expected_paid _ oa ∅

/-- Discarding the flag and the payment gives the random oracle model run of the program with its
annotations dropped. -/
example (oa : OracleComp (unifSpec + AnnotatedRead.annSpec (fun _ : Bool => Bool)) Unit) :
    Prod.map id Prod.fst <$> (simulateQ (AnnotatedRead.annImpl (fun _ : Bool => Bool) unifSpec
      (QueryImpl.ofLift unifSpec ProbComp)) oa).run (∅, false, 0) =
      (simulateQ (ofFn fun _ : Bool => Bool).romImpl
        (simulateQ (AnnotatedRead.forget (fun _ : Bool => Bool) unifSpec) oa)).run ∅ := by
  rw [AnnotatedRead.map_run_simulateQ_annImpl, AnnotatedRead.lazyImpl_ofLift_unifSpec]

section
open AnnotatedRead

private abbrev R (_ : Unit) := Bool
private abbrev spec := unifSpec + annSpec R
private abbrev side := QueryImpl.id' unifSpec

private def twice : OracleComp spec (Bool × Bool) := do
  let b ← liftM (spec.query (.inr ⟨(), {true}⟩))
  let c ← liftM (spec.query (.inr ⟨(), {b}⟩))
  return (b, c)

private theorem cold (q : Bool × ℝ≥0∞) :
    (annImpl R unifSpec side (.inr ⟨(), {true}⟩)).run (∅, q) =
      (fun b : Bool => (b, (∅ : (ofFn R).QueryCache).cacheQuery () b,
        q.1 || b, q.2 + 1 / 2)) <$> ($ᵗ Bool) := by
  rw [annImpl_inr_run_of_cold side _ (by simp)]
  simp [R, Nat.card_eq_fintype_card]

private theorem warm (b g : Bool) (q : Bool × ℝ≥0∞) :
    (annImpl R unifSpec side (.inr ⟨(), {g}⟩)).run
      ((∅ : (ofFn R).QueryCache).cacheQuery () b, q) =
    pure (b, (∅ : (ofFn R).QueryCache).cacheQuery () b, q) :=
  annImpl_inr_run_of_warm side _ (by simp) q

-- The second annotation is guaranteed correct. It must not change the flag or pay again.
example :
    (simulateQ (annImpl R unifSpec side) twice).run (∅, false, 0) =
      (fun b : Bool => ((b, b), (∅ : (ofFn R).QueryCache).cacheQuery () b, b, (1 : ℝ≥0∞) / 2))
        <$> ($ᵗ Bool) := by
  simp only [twice, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, cold, bind_map_left,
    simulateQ_pure, StateT.run_pure]
  rw [← bind_pure_comp]
  refine bind_congr fun b => ?_
  rw [warm b b]
  simp

-- An initial cached match returns the bit even though the flag stays clear.
example :
    (simulateQ (annImpl R unifSpec side) twice).run
        ((∅ : (ofFn R).QueryCache).cacheQuery () true, false, 0) =
      pure ((true, true), (∅ : (ofFn R).QueryCache).cacheQuery () true, false, 0) := by
  simp only [twice, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, warm, pure_bind,
    simulateQ_pure, StateT.run_pure]
  rw [warm true true, pure_bind]

-- A bound on available keys alone is vacuous here. Freshness also excludes the forbidden key.
example :
    ¬ FreshKeyQueries some (∅ : Set Unit)
      (liftM ((Unit →ₒ Bool).query ()) : OracleComp (Unit →ₒ Bool) Bool) := by
  simp [freshKeyQueries_some_iff]

end

/-! ## A retry loop over three positions -/

example (accepted : Finset Bool) (x : Fin 3) :
    AcceptedScan.retryLoop accepted (fun i : Fin 3 => i) (finRotate 3) 3 x =
      AcceptedScan.scanWithAnswer accepted (fun i : Fin 3 => i)
        (AcceptedScan.orbit (finRotate 3) 3 x) :=
  AcceptedScan.retryLoop_eq_scanWithAnswer _ _ _ _ _

/-! ## A cost that grows by two per counted query -/

example {ι σ α : Type} {spec : OracleSpec ι} {p : ι → Prop} [DecidablePred p]
    {impl : QueryImpl spec (StateT σ ProbComp)} (f : σ → ℕ)
    (up : ∀ t, p t → ∀ s, ∀ z ∈ support ((impl t).run s), f z.2 ≤ f s + 2)
    (flat : ∀ t, ¬ p t → ∀ s, ∀ z ∈ support ((impl t).run s), f z.2 ≤ f s)
    {oa : OracleComp spec α} {q : ℕ} (h : IsQueryBoundP oa p q) (s : σ) (zero : f s = 0) :
    ∀ z ∈ support ((simulateQ impl oa).run s), f z.2 ≤ 2 * q := by
  simpa [zero] using h.cost_le_mul_of_mem_support_run_simulateQ f 2 up flat s

/-- A cost that grows by `mode + 1` per query, with a mode that never changes. -/
def modeCost : QueryImpl (Unit →ₒ Unit) (StateT (ℕ × ℕ) ProbComp) where
  toFun _ := StateT.mk fun s => pure ((), (s.1 + s.2 + 1, s.2))

/-- From a mode of at most one, the cost grows by at most two per query; from a larger mode, which
the run never reaches, a query costs more. -/
example {α : Type} {oa : OracleComp (Unit →ₒ Unit) α} {q : ℕ}
    (h : IsQueryBoundP oa (fun _ => True) q) (m : ℕ) (hm : m ≤ 1) :
    ∀ z ∈ support ((simulateQ modeCost oa).run (0, m)), z.2.1 ≤ 2 * q := by
  have bound := h.cost_le_mul_of_mem_support_run_simulateQ_of_inv (impl := modeCost)
    (fun s => s.2 ≤ 1) (fun s => s.1) 2
    (fun t s hs z hz => by simp_all [modeCost])
    (fun t _ s hs z hz => by simp only [modeCost, StateT.run_mk, support_pure,
      Set.mem_singleton_iff] at hz; subst hz; simp only; omega)
    (fun t ht => absurd trivial ht) (0, m) hm
  simpa using bound

end VCVioTest.HashTreeGenericLemmas
