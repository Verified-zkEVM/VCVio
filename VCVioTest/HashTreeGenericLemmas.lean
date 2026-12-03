/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.OracleComp.QueryTracking.RandomOracle.AnnotatedRead
public import VCVio.OracleComp.QueryTracking.CountingOracle.Wald
public import VCVio.OracleComp.QueryTracking.RandomOracle.AcceptedScan.Orbit
public import VCVio.OracleComp.QueryTracking.QueryBound.StepWeight

/-!
# Generic lemmas for hash-tree proofs on toy instances

Each section applies one generic lemma in the shape a hash-based signature proof uses:
annotated reads of a lazy oracle, the Wald identities, retry loops, and a cost growing by two
per query, with and without an invariant.
-/

public section

open OracleSpec OracleComp
open scoped ENNReal

namespace VCVioTest.HashTreeGenericLemmas

/-! ## Annotated reads with uniform sampling beside them -/

/-- A guess before the first read is charged to the expected payment, with the random oracle
model handler as the lazy handler. -/
example (oa : OracleComp (unifSpec + AnnotatedRead.annSpec (fun _ : Bool => Bool)) Unit) :
    let run := (simulateQ (AnnotatedRead.annImpl (fun _ : Bool => Bool) unifSpec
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

/-! ## Wald identities from zero counts -/

example {ι σ γ : Type} {spec : OracleSpec ι} {so : QueryImpl spec (StateT σ ProbComp)}
    {n v : σ → ℕ} {p : ℝ} (law : BernoulliMoment.CountsTrialsUncapped so n v p)
    (oa : OracleComp spec γ) (s : σ) (h0 : n s = 0) (h1 : v s = 0) :
    (∑' z, Pr{let u ← (simulateQ so oa).run s}[u = z] * (v z.2 : ℝ≥0∞)) ≤
      ENNReal.ofReal p * ∑' z, Pr{let u ← (simulateQ so oa).run s}[u = z] * (n z.2 : ℝ≥0∞) := by
  simpa [h0, h1] using law.run_successes_le oa s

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
