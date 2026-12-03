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
annotated reads of a lazy oracle, the Wald identities, and retry loops. Cache provenance is
applied to a step that writes two entries, and to a handler that sets a target during the run
and keeps its own flag. The last two sections cover descent along a path of slots and a cost
growing by two per query.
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

/-! ## Cache provenance with a target set during the run and the handler's own flag

The state holds the cache, a selected bit and the handler's flag. A signing query writes key `0`
with a fresh bit `b` and selects it; from then on key `1` has the target "the answer is `b`". A
hash query reads key `1` and sets the flag if a fresh answer equals the selected bit. The
selection is overwritten only while key `0` is uncached, so targets stay fixed on the states
where a selection implies that key `0` is cached. -/

/-- The cache, the selected bit and the handler's flag. -/
abbrev St := H.QueryCache × Option Bool × Bool

/-- `true` signs, `false` reads key `1`. -/
noncomputable def signer : QueryImpl (Bool →ₒ Unit) (StateT St ProbComp) where
  toFun
    | true => StateT.mk fun s => match s.1 0 with
      | some _ => pure ((), s)
      | none => (fun b : Bool => ((), (s.1.cacheQuery 0 b, some b, s.2.2))) <$> ($ᵗ Bool)
    | false => StateT.mk fun s => match s.1 1 with
      | some _ => pure ((), s)
      | none =>
        (fun u : Bool => ((), (s.1.cacheQuery 1 u, s.2.1, (s.2.2 || (s.2.1 == some u))))) <$>
          ($ᵗ Bool)

/-- Key `1` has the target "the answer is the selected bit" once a bit is selected. -/
def selTarget (s : St) : (k : Fin 2) → Option (H.Range k → Bool) :=
  fun k => if k = 1 then s.2.1.map fun b u => u == b else none

/-- A selected bit implies that key `0` is cached. -/
def Selected (s : St) : Prop := s.2.1.isSome → (s.1 0).isSome

/-- The outcomes of one step: nothing changes, or a signing writes and selects key `0`, or a
read writes key `1` and updates the flag. -/
theorem mem_support_signer (t : Bool) (s : St) (z : Unit × St)
    (hz : z ∈ support ((signer t).run s)) :
    z.2 = s ∨ (s.1 0 = none ∧ ∃ b, z.2 = (s.1.cacheQuery 0 b, some b, s.2.2)) ∨
      (s.1 1 = none ∧ ∃ u, z.2 = (s.1.cacheQuery 1 u, s.2.1, (s.2.2 || (s.2.1 == some u)))) := by
  rcases t with _ | _
  · cases h : s.1 1 with
    | some w =>
      simp only [signer, h, StateT.run_mk, support_pure, Set.mem_singleton_iff] at hz
      exact .inl (by rw [hz])
    | none =>
      simp only [signer, h, StateT.run_mk, support_map, Set.mem_image] at hz
      obtain ⟨u, -, rfl⟩ := hz
      exact .inr (.inr ⟨rfl, u, rfl⟩)
  · cases h : s.1 0 with
    | some w =>
      simp only [signer, h, StateT.run_mk, support_pure, Set.mem_singleton_iff] at hz
      exact .inl (by rw [hz])
    | none =>
      simp only [signer, h, StateT.run_mk, support_map, Set.mem_image] at hz
      obtain ⟨b, -, rfl⟩ := hz
      exact .inr (.inl ⟨rfl, b, rfl⟩)

theorem keepsEntries_signer :
    CacheProvenance.KeepsEntries signer Selected (fun s => s.1) selTarget := by
  refine ⟨fun t s hs z hz => ?_, fun t s _ z hz k v hk => ?_, fun t s hs z hz k P hP => ?_⟩
  · rcases mem_support_signer t s z hz with e | ⟨h, b, e⟩ | ⟨h, u, e⟩ <;> rw [e]
    · exact hs
    · simp [Selected, QueryCache.cacheQuery_self]
    · simpa [Selected, QueryCache.cacheQuery_of_ne _ _ (by decide : (0 : Fin 2) ≠ 1)] using hs
  · rcases mem_support_signer t s z hz with e | ⟨h, b, e⟩ | ⟨h, u, e⟩ <;> rw [e]
    · exact hk
    · have : k ≠ 0 := by rintro rfl; simp [h] at hk
      simpa [QueryCache.cacheQuery_of_ne _ _ this] using hk
    · have : k ≠ 1 := by rintro rfl; simp [h] at hk
      simpa [QueryCache.cacheQuery_of_ne _ _ this] using hk
  · rcases mem_support_signer t s z hz with e | ⟨h, b, e⟩ | ⟨h, u, e⟩ <;> rw [e]
    · exact hP
    · have : s.2.1 = none := by simpa [Selected, h] using hs
      simp [selTarget, this] at hP
    · simpa [selTarget] using hP

/-- The signer with per-key tags added, keeping its own flag. -/
noncomputable def tagged :
    QueryImpl (Bool →ₒ Unit) (StateT (St × (Fin 2 → Option Bool)) ProbComp) :=
  signer.extendState fun _ s _ s' tags =>
    CacheProvenance.tagUpdate (fun s => s.1) selTarget s s' tags

theorem provenanceStep_tagged :
    CacheProvenance.ProvenanceStep tagged (fun s => Selected s.1) (fun s => s.1.1)
      (fun s => selTarget s.1) (fun s => s.2) (fun s => s.1.2.2) := by
  refine keepsEntries_signer.provenanceStep_extendState_of_tag _ id (fun s => s.1.2.2)
    (fun _ _ _ _ _ => rfl) (fun t s _ z hz h => ?_) (fun t s _ z hz k v P cold hv hP ok => ?_)
  · obtain ⟨hz, -⟩ := (QueryImpl.mem_support_extendState_run_iff _ _ _ _ _).1 hz
    rcases mem_support_signer t s.1 _ hz with e | ⟨-, b, e⟩ | ⟨-, u, e⟩ <;>
      simp only at e <;> simp [e, h]
  · obtain ⟨hz, -⟩ := (QueryImpl.mem_support_extendState_run_iff _ _ _ _ _).1 hz
    rcases mem_support_signer t s.1 _ hz with e | ⟨-, b, e⟩ | ⟨-, u, e⟩ <;> simp only at e
    · simp [e, cold] at hv
    · obtain rfl : k = 0 := by
        by_contra hk
        simp [e, QueryCache.cacheQuery_of_ne _ _ hk, cold] at hv
      simp [selTarget] at hP
    · obtain rfl : k = 1 := by
        by_contra hk
        simp [e, QueryCache.cacheQuery_of_ne _ _ hk, cold] at hv
      cases hsel : s.1.2.1 with
      | none => simp [selTarget, hsel] at hP
      | some c =>
        simp only [selTarget, hsel, ↓reduceIte, Option.map_some, Option.some.injEq] at hP
        subst hP
        simp only [e, QueryCache.cacheQuery_self, Option.some.injEq] at hv
        subst hv
        simp_all

/-- A key written while it had a target, whose value satisfies that target, has set the
signer's own flag. Here the target of key `1` is set by a signing query during the run. -/
example {α : Type} (oa : OracleComp (Bool →ₒ Unit) α) (z : α × St × (Fin 2 → Option Bool))
    (hz : z ∈ support ((simulateQ tagged oa).run ((∅, none, false), fun _ => none)))
    (k : Fin 2) (v : Bool) (P : H.Range k → Bool) (htag : z.2.2 k = some true)
    (hv : z.2.1.1 k = some v) (hP : selTarget z.2.1 k = some P) (ok : P v = true) :
    z.2.1.2.2 = true :=
  (CacheProvenance.provenance_of_mem_support provenanceStep_tagged oa _ (by simp [Selected])
    (fun _ => rfl) z hz).flagged k v P htag hv hP ok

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
