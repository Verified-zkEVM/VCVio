/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.OracleComp.QueryTracking.RandomOracle.AnnotatedRead
public import VCVio.OracleComp.QueryTracking.CountingOracle.Wald
public import VCVio.OracleComp.QueryTracking.RandomOracle.AcceptedScan.Orbit
public import VCVio.OracleComp.QueryTracking.CacheProvenance
public import VCVio.OracleComp.QueryTracking.CacheDescent
public import VCVio.OracleComp.QueryTracking.QueryBound.StepWeight

/-!
# Generic lemmas for hash-tree proofs on toy instances

Each section applies one generic lemma in the shape a hash-based signature proof uses:
annotated reads of a lazy oracle, the Wald identities, retry loops, cache provenance for a step
that writes two entries, descent along a path of slots, and a cost growing by two per query.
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

/-! ## Cache provenance for a step that writes two entries -/

/-- The hash oracle of the toy: two keys with one-bit answers. -/
abbrev H := Fin 2 →ₒ Bool

/-- One query reads both keys of the lazy oracle, writing each one that is not cached. -/
noncomputable def readBoth : QueryImpl (Unit →ₒ Unit) (StateT H.QueryCache ProbComp) where
  toFun _ := StateT.mk fun c => (simulateQ H.randomOracle (do
    let _ ← (liftM (H.query 0) : OracleComp H Bool)
    let _ ← (liftM (H.query 1) : OracleComp H Bool)
    pure ())).run c

/-- Both keys have the target "the answer is `true`" from the start. -/
def target : H.QueryCache → (k : Fin 2) → Option (H.Range k → Bool) := fun _ _ => some id

/-- `readBoth` keeps its entries: each of its reads does. -/
theorem keepsEntries_readBoth :
    CacheProvenance.KeepsEntries readBoth (fun _ => True) id target where
  preserves _ _ _ _ _ := trivial
  cache_mono t c _ z hz k v hk := by
    have one := CacheProvenance.keepsEntries_withCaching uniformSampleImpl
      (fun (_ : H.QueryCache) _ => none) (by simp)
    exact simulateQ_run_preservesInv H.randomOracle (fun c' : H.QueryCache => c' k = some v)
      (fun t' c' h' z' hz' => one.cache_mono t' c' trivial z' hz' k v h') _ c hk z hz
  frozen _ _ _ _ _ _ _ h := h

/-- A key first written during the run with the answer `true` sets the flag, although one step
writes both keys. -/
example {α : Type} (oa : OracleComp (Unit →ₒ Unit) α)
    (z : α × H.QueryCache × (Fin 2 → Option Bool) × Bool)
    (hz : z ∈ support ((simulateQ (readBoth.extendState (CacheProvenance.ghostUpdate id target))
      oa).run (∅, fun _ => none, false)))
    (k : Fin 2) (hk : z.2.1 k = some true) : z.2.2.2 = true :=
  CacheProvenance.flag_of_mem_support keepsEntries_readBoth.provenanceStep_extendState oa
    (∅, fun _ => none, false) trivial (fun _ => rfl) z hz hk rfl rfl rfl

/-! ## Descent along a path of slots -/

/-- A two-step path whose last answer matches is honest unless the flag holds. -/
example {I K V Y : Type} (c : (I →ₒ Y).QueryCache) (slot : I → Option K) (honest : K → I)
    (target : K → V) (out : Y → V) (flag : Prop)
    (prov : ∀ x k u, c x = some u → slot x = some k → out u = target k → x = honest k ∨ flag)
    (a b : I × K) (ha : slot a.1 = some a.2) (hb : slot b.1 = some b.2)
    (edge : b.1 = honest b.2 → c.Matches target (fun _ => out) a.1 a.2)
    (last : c.Matches target (fun _ => out) b.1 b.2) :
    flag ∨ (a.1 = honest a.2 ∧ b.1 = honest b.2) := by
  have h := QueryCache.flag_or_forall_honest_of_chain c slot honest target (fun _ => out) flag
    prov [a, b] (by simp [ha, hb]) (by simpa using edge) (by simpa using last)
  simpa using h

/-! ## A cost that grows by two per counted query -/

example {ι σ α : Type} {spec : OracleSpec ι} {p : ι → Prop} [DecidablePred p]
    {impl : QueryImpl spec (StateT σ ProbComp)} (f : σ → ℕ)
    (up : ∀ t, p t → ∀ s, ∀ z ∈ support ((impl t).run s), f z.2 ≤ f s + 2)
    (flat : ∀ t, ¬ p t → ∀ s, ∀ z ∈ support ((impl t).run s), f z.2 ≤ f s)
    {oa : OracleComp spec α} {q : ℕ} (h : IsQueryBoundP oa p q) (s : σ) (zero : f s = 0) :
    ∀ z ∈ support ((simulateQ impl oa).run s), f z.2 ≤ 2 * q := by
  simpa [zero] using h.cost_le_mul_of_mem_support_run_simulateQ f 2 up flat s

end VCVioTest.HashTreeGenericLemmas
