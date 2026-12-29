/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.OracleComp.QueryTracking.AdaptivePrefix
public import VCVio.OracleComp.QueryTracking.RandomOracle.CacheOverlay
public import VCVio.OracleComp.QueryTracking.RandomOracle.LoggedRun
public import VCVio.EvalDist.ProbabilityBounds

/-!
# Adaptive prefixes with interleaved private draws

An execution and a budget continuation receive the same ordered hash log. A third
reading bounds the probability of a terminal event. Private draws average their
continuations, hits follow the recorded reply and fresh calls pay a local hazard.
-/

public section

open OracleSpec MeasureTheory PFunctor
open scoped ENNReal

namespace OracleComp.RandomizedPrefix

variable {D Y X R C : Type}

/-- Uniform private draws on the left and shared hash requests on the right. -/
abbrev Spec (D Y : Type) := unifSpec + (D →ₒ Y)
/-- A computation that can interleave private draws and hash calls. -/
abbrev Program (D Y X : Type) := OracleComp (Spec D Y) X
/-- Chronological hash calls and replies, including cache hits. -/
abbrev Log (D Y : Type) := (D →ₒ Y).QueryLog
/-- The current partial table of the shared random function. -/
abbrev Cache (D Y : Type) := (D →ₒ Y).QueryCache

/-- Continue with the cumulative ordered hash log. Private draws leave it unchanged. -/
@[expose] def logStep : OpSpec (Spec D Y).toPFunctor (Log D Y → Program D Y R)
  | .inl n, k, log => do
    let b ← (Spec D Y).query (.inl n)
    k b log
  | .inr t, k, log => do
    let b ← (Spec D Y).query (.inr t)
    k b (log ++ [⟨t, b⟩])

/-- Run a segment, passing all reads including hits to the continuation. -/
@[expose] def logged (p : Program D Y X) (finish : X → Log D Y → Program D Y R) :=
  FreeM.wpFold logStep p finish

@[simp] theorem logged_pure (x : X) (finish : X → Log D Y → Program D Y R) :
    logged (pure x) finish = finish x := rfl

theorem logged_coin (n : ℕ) (k : Fin (n + 1) → Program D Y X)
    (finish : X → Log D Y → Program D Y R) (log : Log D Y) :
    logged (liftM ((Spec D Y).query (.inl n)) >>= k) finish log =
      liftM ((Spec D Y).query (.inl n)) >>= fun b => logged (k b) finish log := rfl

theorem logged_hash (t : D) (k : Y → Program D Y X)
    (finish : X → Log D Y → Program D Y R) (log : Log D Y) :
    logged (liftM ((Spec D Y).query (.inr t)) >>= k) finish log =
      liftM ((Spec D Y).query (.inr t)) >>= fun b =>
        logged (k b) finish (log ++ [⟨t, b⟩]) := rfl

/-- Hash budget, number of populated keys, current cache and ordered log. -/
abbrev Cost (D Y : Type) := ℕ → ℕ → Cache D Y → Log D Y → ℝ≥0∞

/-- The local charge is a numerator in units of one uniform answer. -/
@[expose] noncomputable def costStep [DecidableEq D] (charge : ℕ → Log D Y → ℕ) :
    OpSpec (Spec D Y).toPFunctor (Cost D Y)
  | .inl n, k, m, j, cache, log =>
    ∫⁻ b : Fin (n + 1), k b m j cache log ∂𝒟[(liftM (unifSpec.query n) : ProbComp _)]
  | .inr t, k, m, j, cache, log =>
    match cache t with
    | some b => k b (m - 1) j cache (log ++ [⟨t, b⟩])
    | none => charge j log + ⨆ b : Y,
        k b (m - 1) (j + 1) (cache.cacheQuery t b) (log ++ [⟨t, b⟩])

/-- Probability bound numerator for the actual program, with a terminal cost at each leaf. -/
@[expose] noncomputable def cost [DecidableEq D] (charge : ℕ → Log D Y → ℕ)
    (p : Program D Y X) (terminal : X → Cost D Y) : Cost D Y :=
  FreeM.wpFold (costStep charge) p terminal

variable [DecidableEq D] [SampleableType Y]

/-- Run the combined program in one lazy oracle from the specified table. -/
@[expose] def run (p : Program D Y R) (cache : Cache D Y) : ProbComp R :=
  (simulateQ (D →ₒ Y).romImpl p).run' cache

private theorem run_coin (n : ℕ) (k : Fin (n + 1) → Program D Y R) (cache : Cache D Y) :
    run (liftM ((Spec D Y).query (.inl n)) >>= k) cache =
      (liftM (unifSpec.query n) : ProbComp _) >>= fun b => run (k b) cache := by
  simp only [run, simulateQ_bind, simulateQ_spec_query, StateT.run'_eq, StateT.run_bind,
    map_bind, romImpl, QueryImpl.add_apply_inl, unifFwdImpl]
  rfl

private theorem run_hash (t : D) (k : Y → Program D Y R) (cache : Cache D Y) :
    run (liftM ((Spec D Y).query (.inr t)) >>= k) cache =
      ((D →ₒ Y).randomOracle t).run cache >>= fun z => run (k z.1) z.2 := by
  rw [run, simulateQ_bind, simulateQ_spec_query, StateT.run'_eq, StateT.run_bind, map_bind]
  rfl

/-- The precondition of a segment may include coherence, the size of the table
and stability of every earlier checkpoint. -/
abbrev Invariant (D Y : Type) := ℕ → Cache D Y → Log D Y → Prop

/-- Fresh replies leaving the invariant cost at most the stated local charge. -/
structure Safe (I : Invariant D Y) (charge : ℕ → Log D Y → ℕ) : Prop where
  hit : ∀ j cache log, I j cache log → ∀ t b, cache t = some b →
    I j cache (log ++ [⟨t, b⟩])
  miss : ∀ j cache log, I j cache log → ∀ t, cache t = none →
    Pr{let b ← $ᵗ Y}[¬ I (j + 1) (cache.cacheQuery t b) (log ++ [⟨t, b⟩])] ≤
      (charge j log : ℝ≥0∞) * (Nat.card Y : ℝ≥0∞)⁻¹

/-- The continuation used for accounting may omit honest verification, while the
execution includes it. Both receive the same prefix log. -/
@[expose] def Bounds (ok : C → Prop) (I : Invariant D Y) (win : R → Prop)
    (finish : Log D Y → Program D Y R) (account : Log D Y → Program D Y C)
    (price : Cost D Y) : Prop :=
  ∀ m j cache log, I j cache log → IsQueryBoundP (account log) (·.isRight) m →
    (∀ z ∈ support (account log), ok z) →
    Pr{let z ← run (finish log) cache}[win z] ≤
      price m j cache log * (Nat.card Y : ℝ≥0∞)⁻¹

/-- Compare the two logged executions and the numerical interpretation in one
fold. Even at a zero hash budget, any number of private draws can intervene. -/
theorem bounds_logged {I : Invariant D Y} {charge : ℕ → Log D Y → ℕ}
    (safe : Safe I charge) (ok : C → Prop) (win : R → Prop) (p : Program D Y X)
    (finish : X → Log D Y → Program D Y R) (account : X → Log D Y → Program D Y C)
    (terminal : X → Cost D Y)
    (hleaf : ∀ x, Bounds ok I win (finish x) (account x) (terminal x)) :
    Bounds ok I win (logged p finish) (logged p account) (cost charge p terminal) := by
  let Φ := (logStep (D := D) (Y := Y) (R := R)).prod (logStep (R := C))
  let rel := fun pair : (Log D Y → Program D Y R) × (Log D Y → Program D Y C) =>
    Bounds ok I win pair.1 pair.2
  suffices rel (FreeM.wpFold Φ p (fun x => (finish x, account x))) (cost charge p terminal) by
    unfold Φ at this
    rw [FreeM.wpFold_prod] at this
    exact this
  unfold cost
  refine FreeM.wpFold_rel (Φ := Φ) (Ψ := costStep charge) rel ?_ p hleaf
  intro a k g ih m j cache log hI hq hok
  cases a with
  | inl n =>
    change IsQueryBoundP (liftM ((Spec D Y).query (.inl n)) >>=
      fun b => (k b).2 log) (·.isRight) m at hq
    rw [isQueryBoundP_query_bind_iff] at hq
    change Pr{let z ← run (liftM ((Spec D Y).query (.inl n)) >>=
      fun b => (k b).1 log) cache}[win z] ≤ _
    rw [run_coin, prEvent_bind_eq_lintegral_of_discrete]
    change _ ≤ (∫⁻ b : Fin (n + 1), g b m j cache log ∂𝒟[(liftM (unifSpec.query n) :
      ProbComp _)]) * (Nat.card Y : ℝ≥0∞)⁻¹
    rw [← lintegral_mul_const _ Measurable.of_discrete]
    refine lintegral_mono fun b => ih b m j cache log hI (by simpa using hq.2 b) ?_
    exact fun z hz => hok z ((mem_support_bind_iff _ _ _).2 ⟨b, by simp, hz⟩)
  | inr t =>
    change IsQueryBoundP (liftM ((Spec D Y).query (.inr t)) >>=
      fun b => (k b).2 (log ++ [⟨t, b⟩])) (·.isRight) m at hq
    rw [isQueryBoundP_query_bind_iff] at hq
    have next (b : Y) : IsQueryBoundP ((k b).2 (log ++ [⟨t, b⟩])) (·.isRight) (m - 1) := by
      simpa using hq.2 b
    change Pr{let z ← run (liftM ((Spec D Y).query (.inr t)) >>=
      fun b => (k b).1 (log ++ [⟨t, b⟩])) cache}[win z] ≤ _
    have nextOk (b : Y) : ∀ z ∈ support ((k b).2 (log ++ [⟨t, b⟩])), ok z :=
      fun z hz => hok z ((mem_support_bind_iff _ _ _).2 ⟨b, by simp, hz⟩)
    rw [run_hash, randomOracle.run_eq]
    cases ht : cache t with
    | some b =>
      simp only [ht, pure_bind, costStep]
      exact ih b (m - 1) j cache _ (safe.hit j cache log hI t b ht) (next b) (nextOk b)
    | none =>
      simp only [ht, bind_assoc, pure_bind, costStep, add_mul]
      refine (prEvent_bind_le_prEvent_add ($ᵗ Y) _
        (fun b => ¬ I (j + 1) (cache.cacheQuery t b) (log ++ [⟨t, b⟩])) win ?_).trans
        (add_le_add (safe.miss j cache log hI t ht) le_rfl)
      intro b hb
      exact (ih b (m - 1) (j + 1) _ _ (not_not.mp hb) (next b) (nextOk b)).trans
        (mul_le_mul' (le_iSup (fun v : Y => g v (m - 1) (j + 1) (cache.cacheQuery t v)
          (log ++ [⟨t, v⟩])) b) le_rfl)

omit [SampleableType Y] in
/-- A uniform envelope for the cache-sensitive fold. Its two inequalities concern
only hash calls. Private draws may occur between any two of them. -/
theorem cost_le (charge : ℕ → Log D Y → ℕ) (V : ℕ → ℕ → ℕ)
    (hit : ∀ m j, 0 < m → V (m - 1) j ≤ V m j)
    (miss : ∀ m j log, 0 < m → charge j log + V (m - 1) (j + 1) ≤ V m j)
    (p : Program D Y X) (account : X → Log D Y → Program D Y C)
    (terminal : X → Cost D Y)
    (hleaf : ∀ x m j cache log, terminal x m j cache log ≤ V m j)
    (m j : ℕ) (cache : Cache D Y) (log : Log D Y)
    (hq : IsQueryBoundP (logged p account log) (·.isRight) m) :
    cost charge p terminal m j cache log ≤ V m j := by
  induction p using OracleComp.inductionOn generalizing m j cache log with
  | pure x => exact hleaf x m j cache log
  | query_bind a k ih =>
    cases a with
    | inl n =>
      rw [logged_coin, isQueryBoundP_query_bind_iff] at hq
      change (∫⁻ b : Fin (n + 1), cost charge (k b) terminal m j cache log
        ∂𝒟[(liftM (unifSpec.query n) : ProbComp _)]) ≤ _
      refine (lintegral_mono (g := fun _ => (V m j : ℝ≥0∞)) fun b =>
        ih b m j cache log (by simpa using hq.2 b)).trans ?_
      rw [lintegral_const]
      exact mul_le_of_le_one_right' (measure_le_one _ _)
    | inr t =>
      rw [logged_hash, isQueryBoundP_query_bind_iff] at hq
      have hm : 0 < m := by simpa using hq.1
      change costStep charge (.inr t) (fun b => cost charge (k b) terminal) m j cache log ≤ _
      simp only [costStep]
      split
      · rename_i b hb
        exact (ih b _ j cache _ (by simpa using hq.2 b)).trans (Nat.cast_le.mpr (hit m j hm))
      · refine le_trans ?_ (Nat.cast_le (α := ℝ≥0∞) |>.mpr (miss m j log hm))
        rw [Nat.cast_add]
        exact add_le_add le_rfl (iSup_le fun b =>
          ih b (m - 1) (j + 1) _ _ (by simpa using hq.2 b))

omit [DecidableEq D] [SampleableType Y] in
/-- Deterministic programs lifted to the right summand preserve the entire ordered log. -/
theorem logged_liftComp (p : OracleComp (D →ₒ Y) X)
    (f : X → Log D Y → OracleComp (D →ₒ Y) R) (log : Log D Y) :
    logged (liftComp p (Spec D Y)) (fun x l => liftComp (f x l) (Spec D Y)) log =
      liftComp (p.withQueryLog >>= fun z => f z.1 (log ++ z.2)) (Spec D Y) := by
  induction p using OracleComp.inductionOn generalizing log with
  | pure x => simp [withQueryLog]
  | query_bind t k ih =>
    rw [liftComp_bind]
    change logged (liftM ((Spec D Y).query (.inr t)) >>=
      fun b => liftComp (k b) (Spec D Y)) _ log = _
    rw [logged_hash]
    simp only [ih, withQueryLog_bind, withQueryLog_query, bind_assoc, pure_bind,
      map_eq_pure_bind, Prod.map, id_eq, List.append_assoc, liftComp_bind]
    rfl

/-- For a fixed incoming table, event and continuation, one deterministic tree
attains at least the mixed tree's event probability. It uses only supported
outputs and preserves the worst-case hash budget. Choices after a read may depend
on the answer. No single tree is claimed to work for all tables or events. -/
theorem exists_deterministic (p : Program D Y X)
    (finish : X → Log D Y → Program D Y R) (win : R → Prop)
    (cache : Cache D Y) (log : Log D Y) (m : ℕ)
    (hq : IsQueryBoundP p (·.isRight) m) :
    ∃ d : OracleComp (D →ₒ Y) X, IsTotalQueryBound d m ∧
      (∀ x ∈ support d, x ∈ support p) ∧
      Pr{let z ← run (logged p finish log) cache}[win z] ≤
        Pr{let z ← run (logged (liftComp d (Spec D Y)) finish log) cache}[win z] := by
  induction p using OracleComp.inductionOn generalizing cache log m with
  | pure x =>
    exact ⟨pure x, isTotalQueryBound_pure _ _, fun _ h => by simpa using h, le_rfl⟩
  | query_bind a k ih =>
    rw [isQueryBoundP_query_bind_iff] at hq
    cases a with
    | inl n =>
      obtain ⟨b, _, hb⟩ := Finset.exists_max_image Finset.univ
        (fun b : Fin (n + 1) => Pr{let z ← run (logged (k b) finish log) cache}[win z])
        Finset.univ_nonempty
      obtain ⟨d, hd, hs, hp⟩ := ih b cache log m (by simpa using hq.2 b)
      refine ⟨d, hd, fun x hx => (mem_support_bind_iff _ _ _).2
        ⟨b, by simp, hs x hx⟩, ?_⟩
      rw [logged_coin, run_coin]
      exact (prEvent_bind_le_of_forall_le _ _ _ fun u => hb u (Finset.mem_univ u)).trans hp
    | inr t =>
      let update := fun b : Y => match cache t with
        | some _ => cache
        | none => cache.cacheQuery t b
      choose d hd hs hp using fun b : Y =>
        ih b (update b) (log ++ [⟨t, b⟩]) (m - 1) (by simpa using hq.2 b)
      refine ⟨liftM ((D →ₒ Y).query t) >>= d,
        isTotalQueryBound_query_bind_iff.mpr ⟨by simpa using hq.1, hd⟩, ?_, ?_⟩
      · intro x hx
        obtain ⟨b, _, h⟩ := (mem_support_bind_iff _ _ _).1 hx
        exact (mem_support_bind_iff _ _ _).2 ⟨b, by simp, hs b x h⟩
      · rw [liftComp_bind]
        change _ ≤ Pr{let z ← run (logged (liftM ((Spec D Y).query (.inr t)) >>=
          fun b => liftComp (d b) (Spec D Y)) finish log) cache}[win z]
        rw [logged_hash, logged_hash, run_hash, run_hash, randomOracle.run_eq]
        cases ht : cache t with
        | some b => simpa only [update, ht, pure_bind] using hp b
        | none =>
          simp only [bind_assoc, pure_bind]
          exact prEvent_bind_mono_of_forall_le _ _ _ _ _ fun b => by
            simpa only [update, ht] using hp b

/-- The cache is collision-free, covered by the key budget, and agrees in both
directions with the ordered log. -/
structure Coherent (j : ℕ) (cache : Cache D Y) (log : Log D Y) : Prop where
  noCollision : ¬ CacheHasCollision cache
  keys : ∃ keys : Finset D, keys.card ≤ j ∧ ∀ t, cache t ≠ none → t ∈ keys
  agrees : ∀ e ∈ log, cache e.1 = some e.2
  covered : ∀ t b, cache t = some b → ∃ e ∈ log, e.1 = t ∧ e.2 = b

omit [SampleableType Y] [DecidableEq D] in
theorem coherent_empty : Coherent 0 (∅ : Cache D Y) [] := by
  refine ⟨?_, ⟨∅, by simp, by simp⟩, by simp, by simp⟩
  rintro ⟨_, _, _, _, _, h, _⟩
  simp at h

/-- A predictable target set bounds the risk of losing a history invariant.
A hit is recorded even when the log already contains the same pair. -/
theorem safe_of_targets (Good : Log D Y → Prop) (targets : Log D Y → Finset Y)
    (count : ℕ → ℕ)
    (hit : ∀ log, Good log → ∀ e ∈ log, Good (log ++ [e]))
    (miss : ∀ log, Good log → ∀ t b, b ∉ targets log → Good (log ++ [⟨t, b⟩]))
    (size : ∀ j cache log, Coherent j cache log → Good log → (targets log).card ≤ count j) :
    Safe (fun j cache log => Coherent j cache log ∧ Good log) (fun j _ => j + count j) := by
  constructor
  · rintro j cache log ⟨h, hg⟩ t b hb
    refine ⟨⟨h.noCollision, h.keys,
      QueryCache.log_consistent_append cache log t b hb h.agrees,
      QueryCache.cache_covered_append cache log _ h.covered⟩, ?_⟩
    obtain ⟨e, he, rfl, rfl⟩ := h.covered t b hb
    exact hit log hg e he
  · rintro j cache log ⟨h, hg⟩ t ht
    let : MeasurableSpace Y := ⊤
    have bad : Pr{let b ← $ᵗ Y}[CacheHasCollision (cache.cacheQuery t b) ∨ b ∈ targets log] ≤
        ((j + count j : ℕ) : ℝ≥0∞) * (Nat.card Y : ℝ≥0∞)⁻¹ := by
      rw [prEvent_eq_evalDist_of_discrete, SampleableType.evalDist_uniformSample]
      refine (uniformOn_cacheHasCollision_or_mem_le t h.noCollision h.keys (targets log)).trans ?_
      gcongr
      exact size j cache log h hg
    refine le_trans (prEvent_mono ($ᵗ Y) _ _ ?_) bad
    intro b hb
    by_contra hn
    exact hb ⟨⟨(not_or.mp hn).1, QueryCache.domain_bound_cacheQuery cache t b j h.keys,
      QueryCache.log_consistent_cacheQuery_append cache log t b ht h.agrees,
      QueryCache.cache_covered_cacheQuery_append cache log t b h.covered⟩,
      miss log hg t b (not_or.mp hn).2⟩

omit [DecidableEq D] [SampleableType Y] in
/-- Discarding the log gives ordinary sequencing. -/
theorem logged_const (p : Program D Y X) (f : X → Program D Y R) (log : Log D Y) :
    logged p (fun x _ => f x) log = p >>= f := by
  induction p using OracleComp.inductionOn generalizing log with
  | pure x => rw [logged_pure, pure_bind]
  | query_bind t k ih =>
    cases t with
    | inl n => simp only [logged_coin, ih, bind_assoc]
    | inr t => simp only [logged_hash, ih, bind_assoc]

/-- A bound for every deterministic opening with supported outputs transfers to
an interleaved opening. The verifier sees exactly the ordered opening log. -/
theorem run_logged_le_of_deterministic [UniformAnswerMeasure (D →ₒ Y)]
    (p : Program D Y X) (finish : X → Log D Y → OracleComp (D →ₒ Y) R)
    (win : R → Prop) (cache : Cache D Y) (m : ℕ) (hq : IsQueryBoundP p (·.isRight) m)
    {ε : ℝ≥0∞}
    (h : ∀ d : OracleComp (D →ₒ Y) X, IsTotalQueryBound d m →
      (∀ x ∈ support d, x ∈ support p) →
      Pr{let z ← (simulateQ (D →ₒ Y).cachingOracle
        (d.withQueryLog >>= fun r => finish r.1 r.2)).run cache}[win z.1] ≤ ε) :
    Pr{let z ← run (logged p (fun x l => liftComp (finish x l) (Spec D Y)) []) cache}[
      win z] ≤ ε := by
  obtain ⟨d, hd, hs, hp⟩ := exists_deterministic p
    (fun x l => liftComp (finish x l) (Spec D Y)) win cache [] m hq
  refine hp.trans ?_
  rw [logged_liftComp, run]
  simp only [List.nil_append]
  rw [(simulateQ_romImpl_liftComp_run'_evalDistEq _ cache).prEvent_eq,
    withCacheOverlay, StateT.run'_eq, prEvent_map]
  exact h d hd hs

/-- The operational logged prefix exposes the same answers, in the same order,
as the instrumented lazy oracle. This includes all reads made by inlined handlers.
The continuation receives the very table that produced those answers. -/
theorem run_logged (p : Program D Y X) (finish : X → Log D Y → Program D Y R)
    (cache : Cache D Y) (log : Log D Y) :
    run (logged p finish log) cache =
      randomOracleLoggedRun p cache >>= fun z =>
        run (finish z.1.1 (log ++ z.1.2)) z.2 := by
  induction p using OracleComp.inductionOn generalizing cache log with
  | pure x => simp [randomOracleLoggedRun]
  | query_bind t k ih =>
    cases t with
    | inl n =>
      rw [logged_coin, run_coin, randomOracleLoggedRun_bind,
        randomOracleLoggedRun_uniformQuery]
      simp only [bind_assoc, bind_map_left, List.nil_append, ih]
      rfl
    | inr t =>
      rw [logged_hash, run_hash, randomOracleLoggedRun_bind, randomOracleLoggedRun_hashQuery]
      simp only [bind_assoc, bind_map_left, ih, List.append_assoc]

omit [DecidableEq D] [SampleableType Y] in
/-- Recording an ordered read history adds no calls and erases no calls. -/
theorem isQueryBoundP_logged_iff (p : Program D Y X) (log : Log D Y) (m : ℕ) :
    IsQueryBoundP (logged p (fun x l => pure (x, l)) log) (·.isRight) m ↔
      IsQueryBoundP p (·.isRight) m := by
  induction p using OracleComp.inductionOn generalizing m log with
  | pure x => simp
  | query_bind t k ih =>
    cases t with
    | inl n => simp only [logged_coin, isQueryBoundP_query_bind_iff, ih]
    | inr t => simp only [logged_hash, isQueryBoundP_query_bind_iff, ih]

end OracleComp.RandomizedPrefix
