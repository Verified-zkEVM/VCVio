/-
Copyright (c) 2026 Quang Dao, Oleksandr Vovkotrub. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Oleksandr Vovkotrub
-/

module

public import VCVio.CryptoFoundations.FiatShamir.WithAbort.Security.ReadRecordBound

/-!
# EUF-CMA for Fiat-Shamir with aborts: HopLemmas

The hybrid hop lemmas, stated per key pair under pointwise hypotheses at
that key; the good-key event and `δ` enter only once, in the final averaging over
key generation.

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

section scaffold

variable (sim : Stmt → ProbComp (Option (Commit × Chal × Resp)))
variable (adv : SignatureAlg.UnforgeableAdversary
  (FiatShamirWithAbort.inROM ids hr M maxAttempts))

/-! ## Hop lemmas

Each hop is stated per key pair, under pointwise hypotheses at that key; the good-key
event and `δ` enter only once, in the final averaging over `hr.gen`. -/

/-- G₀ bridge: at every key pair produced by key generation, the real-signing hybrid
experiment reproduces the success probability of the standard unforgeability experiment
`SignatureAlg.unforgeableExperiment` under `runtime M`.

Distributional content: the runtime's `withStateOracle randomOracle` semantics of the
experiment (with its `WriterT` signing log) coincides with the single-cache-layer
presentation, with the `WriterT` log projected to the signed-message list. The proof is
a `simulateQ` commutation argument in the style of `roSim.run'_liftM_bind` and the
correctness proof in `FiatShamirWithAbort.correct`. -/
lemma unforgeableAdvantage_eq_hybridExpAtKey_real :
    SignatureAlg.unforgeableAdvantage (runtime M) adv =
      Pr{let x ← (do
        let (pk, sk) ← hr.gen
        hybridExpAtKey ids hr M maxAttempts adv (realSignBody ids M maxAttempts pk sk)
            pk)}[x = true] := by
  classical
  set base : QueryImpl (unifSpec + (M × Commit →ₒ Chal))
      (StateT ((M × Commit →ₒ Chal).QueryCache) ProbComp) :=
    unifFwdImpl (M × Commit →ₒ Chal) +
      (randomOracle : QueryImpl (M × Commit →ₒ Chal)
        (StateT ((M × Commit →ₒ Chal).QueryCache) ProbComp)) with hbase
  -- `base` matches the runtime's `withStateOracle` interpreter: both lift `unifSpec` by
  -- `liftTarget` (`unifFwdImpl` is exactly that) and use the caching `randomOracle`.
  have hrt : ∀ (oa : OracleComp (unifSpec + (M × Commit →ₒ Chal)) Bool),
      (runtime M).evalDist oa {true} = Pr{let x ← (simulateQ base oa).run' ∅}[x = true] :=
    fun oa => by rw [runtime_evalDist_eq_simulateQ_run', ← prEvent_eq_evalDist_singleton, hbase]
  unfold SignatureAlg.unforgeableAdvantage SignatureAlg.unforgeableExperiment
  rw [hrt]
  rw [show (FiatShamirWithAbort ids hr M maxAttempts).keygen =
    (liftM hr.gen : OracleComp (unifSpec + (M × Commit →ₒ Chal)) (Stmt × Wit)) from rfl]
  rw [simulateQ_bind, roSim.run'_liftM_bind]
  refine congrArg (fun mx : ProbComp Bool => Pr{let x ← mx}[x = true])
    (bind_congr fun pksk => ?_)
  obtain ⟨pk, sk⟩ := pksk
  simp only []
  rw [hybridExpAtKey_eq_run_bind]
  -- Fuse the inner WriterT-logging `simulateQ` pass with the outer cache simulation
  -- `simulateQ base` via `writerTMapBase`, so the whole left-hand experiment becomes a
  -- single `simulateQ` over the run-normal-form cache base, still carrying the WriterT log.
  rw [SignatureAlg.runWithSigningOracle_def, QueryImpl.passthrough_add, simulateQ_bind,
    StateT.run'_eq, StateT.run_bind, QueryImpl.simulateQ_writerTMapBase_run]
  -- Remaining: reconcile the fused WriterT-log-over-`StateT cache` run with the hybrid's
  -- flat `StateT (cache × List M)` run. The bridge follows the Sigma-side recipe in
  -- `FiatShamir/Sigma/Stateful/Compatibility.lean`:
  --   1. `base.writerTMapBase implW = (toQueryImpl _).liftTarget _ + (realSignBody …).withLogging`
  --      (a per-query handler equality; the signing handler is `simulateQ base (sign …) =
  --      realSignBody`);
  --   2. `QueryImpl.map_run_withLogging_inputs_eq_run_appendInputLog` rewrites the WriterT log
  --      into a `StateT (List M)` input log carrying `[] ++ log.map fst`;
  --   3. `OracleComp.simulateQ_flattenStateT_run` flattens the nested `StateT (List M)
  --      (StateT cache ProbComp)` into the hybrid's flat `StateT (cache × List M) ProbComp`;
  --   4. a state-projection (`map_run_simulateQ_eq_of_query_map_eq`) matches the flattened
  --      handler against `hybridBaseImpl + hybridSignImpl realSignBody` (the lists differ only
  --      by append-vs-prepend ordering, which is invisible to the freshness check);
  --   5. the verify tail matches `hybridVerifyCont` with `wasQueried msg ↔ msg ∈ signed`
  --      via `QueryLog.wasQueried_eq_decide_mem_map_fst`.
  have hHandler : base.writerTMapBase
      ((QueryImpl.id' (unifSpec + (M × Commit →ₒ Chal))).liftTarget
          (WriterT (QueryLog (M →ₒ Option (Commit × Resp)))
            (OracleComp (unifSpec + (M × Commit →ₒ Chal)))) +
        (FiatShamirWithAbort.inROM ids hr M maxAttempts).signingOracle pk sk) =
      base.liftTarget
          (WriterT (QueryLog (M →ₒ Option (Commit × Resp)))
            (StateT ((M × Commit →ₒ Chal).QueryCache) ProbComp)) +
        QueryImpl.withLogging
          (⟨realSignBody ids M maxAttempts pk sk⟩ :
            QueryImpl (M →ₒ Option (Commit × Resp))
              (StateT ((M × Commit →ₒ Chal).QueryCache) ProbComp)) := by
    ext t : 1
    rcases t with bq | sq
    · ext s
      simp [QueryImpl.writerTMapBase, QueryImpl.add_apply_inl, base, unifFwdImpl]
    · ext s
      simp [QueryImpl.writerTMapBase, QueryImpl.add_apply_inr, SignatureAlg.signingOracle,
        QueryImpl.withLogging_apply, FiatShamirWithAbort, realSignBody, base]
  rw [hHandler]
  -- Provide the cache base as a `HasQuery` instance so the WriterT-log → input-list replay
  -- lemma `QueryImpl.map_run_withLogging_inputs_eq_run_appendInputLog` matches
  -- `base.liftTarget _` (it equals `(HasQuery.toQueryImpl).liftTarget _` for this instance).
  let hq : HasQuery (unifSpec + (M × Commit →ₒ Chal))
      (StateT ((M × Commit →ₒ Chal).QueryCache) ProbComp) := base.toHasQuery
  -- Replay the WriterT log into a `StateT (List M)` input log, flatten the nested
  -- `StateT (List M) (StateT cache ProbComp)` to `StateT (List M × cache) ProbComp`, and
  -- match the flattened handler against `hybridBaseImpl + hybridSignImpl realSignBody` under
  -- the state swap `(List M × cache) → (cache × List M)`.
  set so : QueryImpl (M →ₒ Option (Commit × Resp))
      (StateT ((M × Commit →ₒ Chal).QueryCache) ProbComp) :=
    ⟨realSignBody ids M maxAttempts pk sk⟩ with hso
  -- (a) the WriterT-log run, mapped to `(out, log.map fst)`, equals the `appendInputLog` run.
  have hreplay := QueryImpl.map_run_withLogging_inputs_eq_run_appendInputLog
    (spec₀ := unifSpec + (M × Commit →ₒ Chal)) (loggedSpec := M →ₒ Option (Commit × Resp))
    (m₀ := StateT ((M × Commit →ₒ Chal).QueryCache) ProbComp)
    so (adv.main pk) ([] : List M)
  simp only [] at hreplay
  -- The flattened `appendInputLog` handler.
  set implAppend : QueryImpl
      ((unifSpec + (M × Commit →ₒ Chal)) + (M →ₒ Option (Commit × Resp)))
      (StateT (List M) (StateT ((M × Commit →ₒ Chal).QueryCache) ProbComp)) :=
    (HasQuery.toQueryImpl (spec := unifSpec + (M × Commit →ₒ Chal))
      (m := StateT ((M × Commit →ₒ Chal).QueryCache) ProbComp)).liftTarget
        (StateT (List M) (StateT ((M × Commit →ₒ Chal).QueryCache) ProbComp)) +
      QueryImpl.appendInputLog so with himplAppend
  -- (c) the flattened handler equals `hybridBaseImpl + hybridSignImpl realSignBody` after
  -- swapping the joint state `(List M × cache) → (cache × List M)`.
  -- `proj` swaps the components and reverses the list: the hybrid prepends each signed
  -- message (`msg :: l`) while `appendInputLog` appends it (`l ++ [msg]`), and reversing
  -- reconciles the two orderings step by step.
  set proj : List M × (M × Commit →ₒ Chal).QueryCache →
      (M × Commit →ₒ Chal).QueryCache × List M := fun s => (s.2, s.1.reverse) with hproj
  have hmatch : ∀ (t : ((unifSpec + (M × Commit →ₒ Chal)) +
        (M →ₒ Option (Commit × Resp))).Domain)
      (s : List M × (M × Commit →ₒ Chal).QueryCache),
      Prod.map id proj <$> (implAppend.flattenStateT t).run s =
        ((hybridBaseImpl (Commit := Commit) (Chal := Chal) M +
          hybridSignImpl M so) t).run (proj s) := by
    rintro ((tu | tro) | tsign) ⟨l, c⟩
    · simp only [hproj, himplAppend, QueryImpl.flattenStateT, QueryImpl.add_apply_inl,
        QueryImpl.liftTarget_apply, HasQuery.toQueryImpl_apply, hybridBaseImpl, unifFwdImpl]
      rfl
    · have hlhs : (implAppend.flattenStateT (Sum.inl (Sum.inr tro))).run (l, c) =
          roStep M c tro >>= fun a => pure (a.1, (l, a.2)) := by
        rw [himplAppend]
        simp only [QueryImpl.flattenStateT, QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply,
          StateT.run_mk]
        erw [StateT.run_monadLift]
        have hbq : (HasQuery.toQueryImpl (spec := unifSpec + (M × Commit →ₒ Chal))
            (m := StateT ((M × Commit →ₒ Chal).QueryCache) ProbComp) (Sum.inr tro)).run c
            = roStep M c tro := randomOracle_run_eq_roStep M c tro
        rw [StateT.run_bind]
        erw [hbq]
        simp [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp, monad_norm]
      rw [hlhs, hproj]
      simp only [QueryImpl.add_apply_inl]
      erw [hybridBaseImpl_run_ro]
      simp [map_eq_bind_pure_comp, bind_assoc, Function.comp]
    · have hlhs : (implAppend.flattenStateT (Sum.inr tsign)).run (l, c) =
          (so tsign).run c >>= fun a => pure (a.1, (l ++ [tsign], a.2)) := by
        simp [himplAppend, QueryImpl.flattenStateT, QueryImpl.add_apply_inr,
          QueryImpl.appendInputLog_apply, StateT.run_mk, StateT.run_bind, StateT.run_monadLift,
          StateT.run_modifyGet, modify, map_eq_bind_pure_comp, bind_assoc, Function.comp,
          monad_norm]
      rw [hlhs, hproj]
      simp only [QueryImpl.add_apply_inr]
      erw [hybridSignImpl_run]
      simp [map_eq_bind_pure_comp, bind_assoc, Function.comp, List.reverse_append]
  have hflat := fun {β : Type}
      (oa : OracleComp ((unifSpec + (M × Commit →ₒ Chal)) +
        (M →ₒ Option (Commit × Resp))) β) (s : List M × (M × Commit →ₒ Chal).QueryCache) =>
    OracleComp.map_run_simulateQ_eq_of_query_map_eq implAppend.flattenStateT
      (hybridBaseImpl (Commit := Commit) (Chal := Chal) M + hybridSignImpl M so)
      proj hmatch oa s
  -- Final assembly (steps b/d): chain `hreplay` (WriterT-log → `appendInputLog`),
  -- `OracleComp.simulateQ_flattenStateT_run` (flatten the nested `StateT (List M) (StateT cache)`
  -- to `StateT (List M × cache)`), and `hflat` (the `proj`-projection to the hybrid run on
  -- `(cache × List M)`), then identify the verify tail with `hybridVerifyCont` using
  -- `QueryLog.wasQueried_eq_decide_mem_map_fst` (`wasQueried msg ↔ msg ∈ log.map fst ↔
  -- msg ∈ (final signed list).reverse`, membership-invariant under the `proj` list reversal).
  -- (b) Apply `.run ∅` to `hreplay` (a `StateT cache` identity) to obtain a `ProbComp`
  -- identity for the cache-run of the WriterT log, with the log already projected to its
  -- list of queried messages.
  have hreplay' := congrArg
    (fun (g : StateT ((M × Commit →ₒ Chal).QueryCache) ProbComp _) => g.run ∅) hreplay
  simp only [StateT.run_map] at hreplay'
  -- (c) Flatten the nested `StateT (List M) (StateT cache)` run into the joint-state run.
  have hflatten := OracleComp.simulateQ_flattenStateT_run implAppend (adv.main pk) ([] : List M)
    (∅ : (M × Commit →ₒ Chal).QueryCache)
  -- (d) Project the joint-state run onto the hybrid run via `proj`.
  have hflatHybrid := hflat (adv.main pk) (([], ∅) : List M × (M × Commit →ₒ Chal).QueryCache)
  rw [hproj] at hflatHybrid
  simp only [List.reverse_nil] at hflatHybrid
  -- Rewrite the hybrid run on the right as a pure relabelling of the cache-run of the
  -- WriterT-logged adversary, sending `(((msg, σ), log), cache)` to
  -- `((msg, σ), (cache, (log.map fst).reverse))`.
  rw [← hflatHybrid, hflatten, ← hreplay']
  simp only [map_bind, bind_assoc, map_pure, pure_bind, Prod.map, id]
  -- The cache base appearing in the left generator is exactly the `HasQuery.toQueryImpl`
  -- instance used by the replayed run (`hq := base.toHasQuery`).
  rw [show (HasQuery.toQueryImpl (spec := unifSpec + (M × Commit →ₒ Chal))
      (m := StateT ((M × Commit →ₒ Chal).QueryCache) ProbComp)) = base from rfl]
  -- Push the relabelling map into the bind so both sides bind over the same generator.
  rw [bind_map_left]
  refine bind_congr fun p => ?_
  -- For each WriterT-run outcome `p = (((msg, σ), log), cache)`, the left verify tail equals
  -- `hybridVerifyCont` at the relabelled state `((msg, σ), (cache, (log.map fst).reverse))`.
  obtain ⟨⟨⟨msg, σ⟩, log⟩, cache⟩ := p
  simp only [hybridVerifyCont]
  rw [simulateQ_bind]
  simp only [simulateQ_pure, StateT.run_bind, StateT.run', map_bind, bind_map_left]
  refine bind_congr fun verified => ?_
  obtain ⟨ok, c⟩ := verified
  simp only [StateT.run_pure, map_pure, List.nil_append, List.mem_reverse,
    QueryLog.wasQueried_eq_decide_mem_map_fst, decide_not]
  -- Both sides are `!decide (msg ∈ log.map fst) && ok`; they differ only in the choice of
  -- `Decidable` instance for the membership test, which is a subsingleton, so `decide`
  -- agrees on the nose after normalising.
  norm_num [Bool.and_left_comm]

/-- Lift a cache-level hybrid handler to one carrying a never-touched bad flag in its
state, so the `expectedQuerySlack` bridge of `ProgramLogic/Relational/SimulateQ.lean`
applies. The flag is preserved on every step, hence stays `false` along any run started
from `false`. -/
@[expose, simps] noncomputable def flagLift {ι : Type} {spec : OracleSpec ι} {σ : Type}
    (impl : QueryImpl spec (StateT σ ProbComp)) :
    QueryImpl spec (StateT (σ × Bool) ProbComp) where
  toFun t := StateT.mk fun p =>
    (fun us : spec.Range t × σ => (us.1, (us.2, p.2))) <$> (impl t).run p.1

lemma flagLift_run {ι : Type} {spec : OracleSpec ι} {σ : Type}
    (impl : QueryImpl spec (StateT σ ProbComp)) (t : spec.Domain) (s : σ) (b : Bool) :
    ((flagLift impl t).run (s, b)) =
      (fun us : spec.Range t × σ => (us.1, (us.2, b))) <$> (impl t).run s := rfl

/-- Forgetting the flag of a flag-lifted run recovers the run of the original handler. -/
private lemma map_run_simulateQ_flagLift {ι : Type} {spec : OracleSpec ι} {σ α : Type}
    (impl : QueryImpl spec (StateT σ ProbComp)) (oa : OracleComp spec α) (s : σ) (b : Bool) :
    Prod.map id (Prod.fst : σ × Bool → σ) <$> (simulateQ (flagLift impl) oa).run (s, b) =
      (simulateQ impl oa).run s := by
  refine OracleComp.map_run_simulateQ_eq_of_query_map_eq (flagLift impl) impl
    (Prod.fst : σ × Bool → σ) (fun t sb => ?_) oa (s, b)
  rw [flagLift_run, Functor.map_map]
  simp only [Prod.map, id_eq, Prod.mk.eta, id_map']

/-- A flag-lifted run started with the flag unset ends with the flag unset. -/
private lemma prEvent_run_simulateQ_flagLift_eq_zero {ι : Type} {spec : OracleSpec ι}
    {σ α : Type} (impl : QueryImpl spec (StateT σ ProbComp)) (oa : OracleComp spec α) (s : σ) :
    Pr{let z ← (simulateQ (flagLift impl) oa).run (s, false)}[z.2.2 = true] = 0 := by
  refine prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hbad => ?_
  have hinv : ∀ y ∈ support ((simulateQ (flagLift impl) oa).run (s, false)),
      y.2.2 = false := by
    refine OracleComp.simulateQ_run_preserves_inv_of_query (flagLift impl)
      (fun s : σ × Bool => s.2 = false) (fun t s hs y hy => ?_) oa (s, false) rfl
    rw [flagLift_run, support_map] at hy
    obtain ⟨us, -, rfl⟩ := hy
    exact hs
  rw [hinv z hz] at hbad
  exact absurd hbad (by decide)

open OracleComp.ProgramLogic.Relational in
/-- Let two handlers agree on every uncharged query and differ in total variation by at most
`querySlack s` on a charged query answered from state `s`. Then the runs of a computation with at
most `queryBudget` charged queries differ by at most the expected accumulated slack of the first
run. -/
private lemma measureETVDist_simulateQ_run_le_expectedQuerySlack_flagLift
    {ι : Type} {spec : OracleSpec ι} {σ α : Type} [MeasurableSpace (α × σ)]
    (impl₁ impl₂ : QueryImpl spec (StateT σ ProbComp))
    (chargedQuery : spec.Domain → Prop) [DecidablePred chargedQuery] (querySlack : σ → ℝ≥0∞)
    (h_step_charged : ∀ t, chargedQuery t → ∀ s : σ,
      letI : MeasurableSpace (spec.Range t × σ) := ⊤
      measureETVDist ((impl₁ t).run s) ((impl₂ t).run s) ≤ querySlack s)
    (h_step_uncharged : ∀ t, ¬ chargedQuery t → ∀ s : σ, (impl₁ t).run s = (impl₂ t).run s)
    (oa : OracleComp spec α) {queryBudget : ℕ} (h_qb : oa.IsQueryBoundP chargedQuery queryBudget)
    (s : σ) :
    measureETVDist ((simulateQ impl₁ oa).run s) ((simulateQ impl₂ oa).run s) ≤
      expectedQuerySlack (flagLift impl₁) chargedQuery querySlack oa queryBudget (s, false) := by
  let : MeasurableSpace (α × σ × Bool) := ⊤
  have h_bridge := measureETVDist_simulateQ_run_le_expectedQuerySlack_add_prEvent_bad
    (flagLift impl₁) (flagLift impl₂) chargedQuery querySlack
    (fun t ht s => by
      let : MeasurableSpace (spec.Range t × σ) := ⊤
      let : MeasurableSpace (spec.Range t × σ × Bool) := ⊤
      rw [flagLift_run, flagLift_run]
      exact (measureETVDist_map_le _ _ _ Measurable.of_discrete).trans (h_step_charged t ht s))
    (fun t ht s => by rw [flagLift_run, flagLift_run, h_step_uncharged t ht s])
    (fun t p hp2 z hz => by
      rw [flagLift_run, support_map] at hz
      obtain ⟨us, -, rfl⟩ := hz
      exact hp2)
    oa h_qb (s, false)
  rw [prEvent_run_simulateQ_flagLift_eq_zero, add_zero] at h_bridge
  rw [← map_run_simulateQ_flagLift impl₁ oa s false, ← map_run_simulateQ_flagLift impl₂ oa s false]
  exact (measureETVDist_map_le _ _ _ Measurable.of_discrete).trans h_bridge

/-- Transport a predicate-targeted query bound across a (propositionally equal) choice of
predicate and `DecidablePred` instance. The predicate is allowed to differ by its match
auxiliary (which arises when the same matches-notation is elaborated in different
modules), and the decidability instance is a subsingleton. -/
lemma isQueryBoundP_cast_pred {ι : Type} {spec : OracleSpec ι} {α : Type}
    {oa : OracleComp spec α} {p₁ p₂ : spec.Domain → Prop}
    {i₁ : DecidablePred p₁} {i₂ : DecidablePred p₂} {n : ℕ} (hp : p₁ = p₂)
    (h : @OracleComp.IsQueryBoundP _ spec α oa p₁ i₁ n) :
    @OracleComp.IsQueryBoundP _ spec α oa p₂ i₂ n := by
  subst hp
  convert h using 2

/-- Arithmetic kernel of the Sign → Prog charge: the discrete first moment of a truncated
geometric series is dominated by the square of its zeroth moment, `∑_{a<m} a·pᵃ ≤
(∑_{a<m} pᵃ)²`. The right-hand convolution `(∑ pᵃ)² = ∑_{i,j} p^{i+j}` collects, for each
`k`, the `k+1` ordered pairs summing to `k`; injecting `(i, j) ↦ (i-j-1, j+1)` exhibits the
left sum as a subset of those nonnegative contributions. -/
lemma sum_natCast_mul_pow_le_sq_sum_pow (p : ℝ) (hp0 : 0 ≤ p) (m : ℕ) :
    ∑ a ∈ Finset.range m, (a : ℝ) * p ^ a ≤ (∑ a ∈ Finset.range m, p ^ a) ^ 2 := by
  rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
  set P := Finset.range m ×ˢ Finset.range m with hP
  set Q := (Finset.range m).sigma (fun i => Finset.range i) with hQ
  have hLHS : ∑ a ∈ Finset.range m, (a : ℝ) * p ^ a = ∑ q ∈ Q, p ^ q.1 := by
    rw [hQ, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hLHS, show (∑ a ∈ P, p ^ a.1 * p ^ a.2) = ∑ a ∈ P, p ^ (a.1 + a.2) from
    Finset.sum_congr rfl fun a _ => by rw [pow_add]]
  have himg : ∑ q ∈ Q, p ^ q.1
      = ∑ r ∈ Q.image (fun q => (q.1 - (q.2 + 1), q.2 + 1)), p ^ (r.1 + r.2) := by
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun q hq => ?_
      rw [hQ, Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hq
      congr 1
      omega
    · intro a ha b hb hab
      rw [Finset.mem_coe, hQ, Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at ha hb
      simp only [Prod.mk.injEq] at hab
      obtain ⟨h1, h2⟩ := hab
      obtain ⟨a1, a2⟩ := a
      obtain ⟨b1, b2⟩ := b
      simp only at *
      have hsnd : a2 = b2 := by omega
      subst hsnd
      have hfst : a1 = b1 := by omega
      subst hfst
      rfl
  rw [himg]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun r _ _ => by positivity)
  intro r hr
  rw [Finset.mem_image] at hr
  obtain ⟨q, hq, rfl⟩ := hr
  rw [hQ, Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hq
  rw [hP, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  omega

/-- One signing query answered by the reprogramming loop and by the real signer, from the same
cache, differs in total variation by at most `signCollisionBound` at the size of that cache. -/
private lemma measureETVDist_hybridSignImpl_run_progSignBody_realSignBody_le
    [MeasurableSpace (Option (Commit × Resp) × (M × Commit →ₒ Chal).QueryCache × List M)]
    (pk : Stmt) (sk : Wit) {ε p_abort : ℝ}
    (hGuess : ∀ cm : Commit,
      Pr{let x ← Prod.fst <$> ids.commit pk sk}[x = cm] ≤ ENNReal.ofReal ε)
    (hAbort : Pr{let x ← ids.honestExecution pk sk}[x = none] ≤ ENNReal.ofReal p_abort)
    (msg : M) (s : (M × Commit →ₒ Chal).QueryCache × List M) :
    measureETVDist ((hybridSignImpl M (progSignBody ids M pk sk · maxAttempts) msg).run s)
        ((hybridSignImpl M (realSignBody ids M maxAttempts pk sk) msg).run s) ≤
      signCollisionBound ε p_abort maxAttempts (QueryCache.enncard s.1) := by
  let : MeasurableSpace (Option (Commit × Resp) × (M × Commit →ₒ Chal).QueryCache) := ⊤
  obtain ⟨c, l⟩ := s
  -- Both signing runs are a single (shared) map over the corresponding cache-level signing
  -- body, so the map drops out of the total variation distance.
  rw [hybridSignImpl_run, hybridSignImpl_run]
  refine le_trans ((measureETVDist_map_le _ _ _ Measurable.of_discrete).trans
    (le_of_eq (measureETVDist_comm _ _))) ?_
  exact measureETVDist_run_fsAbortSignLoop_progSignBody_le
    ids M pk sk msg hGuess hAbort maxAttempts c

/-- If each signing query of the reprogramming hybrid costs `ζ + |cache| * β`, the expected cost
accumulated from the empty cache is at most
`qS * ζ + (qS * qH + qS.choose 2 * ∑ a < maxAttempts, p_abort ^ a) * β`. A signing query adds at
most `∑ a < maxAttempts, p_abort ^ a` cache entries in expectation, and a hash query at most one. -/
private lemma expectedQuerySlack_flagLift_progSignBody_le {α : Type}
    (pk : Stmt) (sk : Wit) {p_abort : ℝ}
    (hAbort : Pr{let x ← ids.honestExecution pk sk}[x = none] ≤ ENNReal.ofReal p_abort)
    (ζ β : ℝ≥0∞)
    (oa : OracleComp ((unifSpec + (M × Commit →ₒ Chal)) + (M →ₒ Option (Commit × Resp))) α)
    {qS qH : ℕ} (hQ : FiatShamir.signHashQueryBound M
      (S' := Option (Commit × Resp)) (oa := oa) qS qH) :
    OracleComp.ProgramLogic.Relational.expectedQuerySlack
        (flagLift (hybridBaseImpl (Commit := Commit) (Chal := Chal) M +
          hybridSignImpl M (progSignBody ids M pk sk · maxAttempts)))
        (· matches .inr _) (fun s => ζ + QueryCache.enncard s.1 * β) oa qS ((∅, []), false) ≤
      (qS : ℝ≥0∞) * ζ + ((qS : ℝ≥0∞) * (qH : ℝ≥0∞) +
        (qS.choose 2 : ℝ≥0∞) * ∑ a ∈ Finset.range maxAttempts, ENNReal.ofReal p_abort ^ a) * β := by
  set σ := (M × Commit →ₒ Chal).QueryCache × List M
  set implProg : QueryImpl ((unifSpec + (M × Commit →ₒ Chal)) + (M →ₒ Option (Commit × Resp)))
      (StateT σ ProbComp) :=
    hybridBaseImpl (Commit := Commit) (Chal := Chal) M +
      hybridSignImpl M (progSignBody ids M pk sk · maxAttempts) with himplProg
  set R : σ → ℝ≥0∞ := fun s => QueryCache.enncard s.1 with hR
  set g : ℝ≥0∞ := ∑ a ∈ Finset.range maxAttempts, ENNReal.ofReal p_abort ^ a
  -- Expected-resource hypotheses for `expectedQuerySlack_expected_resource_le`.
  have h_charged : ∀ (t : _) (p : σ × Bool), p.2 = false → (· matches .inr _) t →
      (OracleComp.ProgramLogic.wp ((flagLift implProg t).run p) fun z => R z.2.1) ≤
        R p.1 + g := by
    rintro (t' | msg) p - hc
    · exact absurd hc (by simp)
    refine (OracleComp.ProgramLogic.wp_eq_tsum _ _ _).trans_le ?_
    rcases p with ⟨⟨c, l⟩, b⟩
    -- Reduce the flag-lifted signing run to the `progSignBody` cache-growth tsum.
    -- The combined-spec `Range (Sum.inr msg)` index of the tsum is only defeq (not
    -- syntactically equal) to `Option (Commit × Resp)`, so we `change` into the
    -- explicit type and rewrite the run as a single map over `progSignBody`.
    have hrun : (flagLift implProg (Sum.inr msg)).run ((c, l), b) =
        (fun x : Option (Commit × Resp) × (M × Commit →ₒ Chal).QueryCache =>
          (x.1, ((x.2, msg :: l), b))) <$>
            (progSignBody ids M pk sk msg maxAttempts).run c := by
      rw [flagLift_run, himplProg, QueryImpl.add_apply_inr]
      change (fun us => (us.1, us.2, b)) <$>
          ((fun ac : Option (Commit × Resp) × (M × Commit →ₒ Chal).QueryCache =>
            (ac.1, (ac.2, msg :: l))) <$> (progSignBody ids M pk sk msg maxAttempts).run c) = _
      rw [Functor.map_map]
    rw [hrun]
    change (∑' z : Option (Commit × Resp) × σ × Bool,
      Pr{let y ← ((fun x : Option (Commit × Resp) × (M × Commit →ₒ Chal).QueryCache =>
        (x.1, ((x.2, msg :: l), b))) <$>
          (progSignBody ids M pk sk msg maxAttempts).run c)}[y = z] * R z.2.1) ≤ _
    rw [map_eq_bind_pure_comp, OracleComp.tsum_prEvent_bind_mul]
    simp only [Function.comp, OracleComp.tsum_prEvent_pure_mul]
    exact tsum_prEvent_run_progSignBody_mul_enncard_le ids M pk sk msg hAbort maxAttempts c
  have h_growth : ∀ (t : _) (p : σ × Bool), p.2 = false →
      ¬ (· matches .inr _) t → (· matches .inl (.inr _)) t →
      ∀ z ∈ support ((flagLift implProg t).run p), R z.2.1 ≤ R p.1 + 1 := by
    rintro ((n | mc) | msg) p - hnc hg z hz
    · exact absurd hg (by simp)
    · rcases p with ⟨⟨c, l⟩, b⟩
      rw [flagLift_run, himplProg, QueryImpl.add_apply_inl] at hz
      replace hz : z ∈ support ((fun us : Chal × σ => (us.1, (us.2, b))) <$>
          ((fun cu : Chal × (M × Commit →ₒ Chal).QueryCache => (cu.1, (cu.2, l))) <$>
            roStep M c mc)) := by
        rw [← hybridBaseImpl_run_ro]; exact hz
      simp only [support_map] at hz
      obtain ⟨cu', ⟨cu'', hcu'', rfl⟩, rfl⟩ := hz
      -- The random-oracle step grows the cache by at most one entry.
      simp only [hR]
      rcases hmc : c mc with _ | v
      · rw [roStep_of_none M hmc] at hcu''
        simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hcu''
        obtain ⟨ch, -, rfl⟩ := hcu''
        exact QueryCache.enncard_cacheQuery_le c mc ch
      · rw [roStep_of_some M hmc] at hcu''
        rw [(by simpa using hcu'' : cu'' = (v, c))]
        exact le_self_add
    · exact absurd hg (by simp)
  have h_free : ∀ (t : _) (p : σ × Bool), p.2 = false →
      ¬ (· matches .inr _) t → ¬ (· matches .inl (.inr _)) t →
      ∀ z ∈ support ((flagLift implProg t).run p), R z.2.1 ≤ R p.1 := by
    rintro ((n | mc) | msg) p - hnc hng z hz
    · -- Uniform query: forwarded without touching the cache.
      rcases p with ⟨⟨c, l⟩, b⟩
      have hrun : (hybridBaseImpl (Commit := Commit) (Chal := Chal) M (.inl n)).run
          (c, l) = (fun x => (x, (c, l))) <$>
            (liftM (unifSpec.query n) : ProbComp (unifSpec.Range n)) := by
        simp only [hybridBaseImpl, QueryImpl.add_apply_inl]
        rfl
      rw [flagLift_run, himplProg, QueryImpl.add_apply_inl] at hz
      replace hz : z ∈ support ((fun us : unifSpec.Range n × σ => (us.1, (us.2, b))) <$>
          ((fun x : unifSpec.Range n => (x, ((c, l) : σ))) <$>
            (liftM (unifSpec.query n) : ProbComp (unifSpec.Range n)))) := by
        rw [← hrun]; exact hz
      simp only [support_map] at hz
      obtain ⟨x, ⟨y, -, rfl⟩, rfl⟩ := hz
      exact le_rfl
    · exact absurd rfl hng
    · exact absurd rfl hnc
  have h := OracleComp.ProgramLogic.Relational.expectedQuerySlack_expected_resource_le
    (flagLift implProg) (· matches .inr _) (· matches .inl (.inr _)) R ζ β g
    h_charged h_growth h_free oa (qS := qS) (qH := qH)
    (isQueryBoundP_cast_pred (by funext x; rcases x with (_ | _) | _ <;> rfl) hQ.1)
    (isQueryBoundP_cast_pred (by funext x; rcases x with (_ | _) | _ <;> rfl) hQ.2)
    ((∅, []) : σ)
  -- The starting cache is empty, so the resource base `R ∅` vanishes.
  have hR0 : R ((∅, []) : σ) = 0 := by rw [hR]; exact QueryCache.enncard_empty
  rwa [hR0, mul_zero, zero_add] at h

/-- The slack of `qS` signing and `qH` hash queries, with guessing bound `ε` and abort bound `p`
per attempt, is at most `qS * ε * (qS + 1) / 2 * S ^ 2 + qS * (qH + 1) * ε * S` for the truncated
geometric sum `S = ∑ j < n, p ^ j`. -/
private lemma signSlack_le_ofReal_sum_pow (qS qH n : ℕ) (ε p : ℝ) (hp₀ : 0 ≤ p) :
    (qS : ℝ≥0∞) * (ENNReal.ofReal ε *
        ∑ a ∈ Finset.range n, (a : ℝ≥0∞) * ENNReal.ofReal p ^ a) +
      ((qS : ℝ≥0∞) * (qH : ℝ≥0∞) +
        (qS.choose 2 : ℝ≥0∞) * ∑ a ∈ Finset.range n, ENNReal.ofReal p ^ a) *
          (ENNReal.ofReal ε * ∑ a ∈ Finset.range n, ENNReal.ofReal p ^ a) ≤
      ENNReal.ofReal (qS * ε * (qS + 1) / 2 * (∑ j ∈ Finset.range n, p ^ j) ^ 2 +
        qS * (qH + 1) * ε * (∑ j ∈ Finset.range n, p ^ j)) := by
  rcases lt_or_ge ε 0 with hε | hε
  · -- `ε < 0`: the `ofReal ε` factors vanish.
    have h0 : ENNReal.ofReal ε = 0 := ENNReal.ofReal_eq_zero.mpr hε.le
    rw [h0, zero_mul, zero_mul, mul_zero, mul_zero, zero_add]
    exact bot_le
  · -- Main case: convert the `ℝ≥0∞` slack into `ofReal` of a real expression.
    set S : ℝ := ∑ a ∈ Finset.range n, p ^ a with hSdef
    set Tm : ℝ := ∑ a ∈ Finset.range n, (a : ℝ) * p ^ a with hTdef
    have hSnn : 0 ≤ S := Finset.sum_nonneg fun a _ => pow_nonneg hp₀ a
    have hTnn : 0 ≤ Tm :=
      Finset.sum_nonneg fun a _ => mul_nonneg (Nat.cast_nonneg a) (pow_nonneg hp₀ a)
    have hSsum : (∑ a ∈ Finset.range n, ENNReal.ofReal p ^ a) = ENNReal.ofReal S := by
      rw [hSdef, ENNReal.ofReal_sum_of_nonneg (fun a _ => pow_nonneg hp₀ a)]
      exact Finset.sum_congr rfl fun a _ => by rw [← ENNReal.ofReal_pow hp₀]
    have hTsum : (∑ a ∈ Finset.range n, (a : ℝ≥0∞) * ENNReal.ofReal p ^ a)
        = ENNReal.ofReal Tm := by
      rw [hTdef, ENNReal.ofReal_sum_of_nonneg
        (fun a _ => mul_nonneg (Nat.cast_nonneg a) (pow_nonneg hp₀ a))]
      exact Finset.sum_congr rfl fun a _ => by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg a), ← ENNReal.ofReal_pow hp₀,
          ENNReal.ofReal_natCast]
    -- The squared geometric sum bounds the weighted sum.
    have hTS : Tm ≤ S ^ 2 := by
      rw [hTdef, hSdef]; exact sum_natCast_mul_pow_le_sq_sum_pow p hp₀ n
    rw [hTsum, hSsum, ← ENNReal.ofReal_mul hε, ← ENNReal.ofReal_mul hε,
      show (qS : ℝ≥0∞) = ENNReal.ofReal qS from (ENNReal.ofReal_natCast qS).symm,
      show (qH : ℝ≥0∞) = ENNReal.ofReal qH from (ENNReal.ofReal_natCast qH).symm,
      show (qS.choose 2 : ℝ≥0∞) = ENNReal.ofReal (qS.choose 2) from
        (ENNReal.ofReal_natCast _).symm]
    rw [← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc
      (qS : ℝ) * (ε * Tm) + (qS * qH + (qS.choose 2 : ℝ) * S) * (ε * S)
          ≤ qS * (ε * S ^ 2) + (qS * qH + (qS.choose 2 : ℝ) * S) * (ε * S) := by
            gcongr
      _ = qS * ε * (qS + 1) / 2 * S ^ 2 + qS * qH * ε * S := by
            rw [Nat.cast_choose_two (K := ℝ)]
            ring
      _ ≤ qS * ε * (qS + 1) / 2 * S ^ 2 + qS * (qH + 1) * ε * S := by
            gcongr
            exact le_add_of_nonneg_right zero_le_one

/-- Hop G₀ → G₁ (Sign → Prog) at a fixed key with capped signing. Write
`S = ∑ j ∈ Finset.range maxAttempts, p_abort ^ j`. Replacing the caching hash with
overwrite reprogramming for every signing attempt costs at most
`qS * ε * (qS + 1) / 2 * S ^ 2 + qS * (qH + 1) * ε * S`.

Each new commitment collides with a cache of size `r` with probability at most `r * ε`.
The sum `S` bounds the expected number of attempts per signing query. The weighted
sum `∑ j < maxAttempts, j * p_abort ^ j` accounts for collisions within that query. The
expected-slack lemma `measureETVDist_simulateQ_run_le_expectedQuerySlack_add_prEvent_bad`
accounts for earlier queries' contribution to the cache. The arithmetic bound
`sum_natCast_mul_pow_le_sq_sum_pow` bounds the weighted sum by `S ^ 2`. -/
lemma prEvent_hybridExpAtKey_real_le_prog_bounded
    (qS qH : ℕ) (ε p_abort : ℝ) (hp₀ : 0 ≤ p_abort)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound M
      (S' := Option (Commit × Resp)) (oa := adv.main pk) qS qH)
    (pk : Stmt) (sk : Wit)
    (hGuess : ∀ cm : Commit,
      Pr{let x ← Prod.fst <$> ids.commit pk sk}[x = cm] ≤ ENNReal.ofReal ε)
    (hAbort : Pr{let x ← ids.honestExecution pk sk}[x = none] ≤ ENNReal.ofReal p_abort) :
    Pr{let x ← (hybridExpAtKey ids hr M maxAttempts adv
        (realSignBody ids M maxAttempts pk sk) pk)}[x = true] ≤
      Pr{let x ← (hybridExpAtKey ids hr M maxAttempts adv
          (progSignBody ids M pk sk · maxAttempts) pk)}[x = true] +
        ENNReal.ofReal (qS * ε * (qS + 1) / 2 *
          (∑ j ∈ Finset.range maxAttempts, p_abort ^ j) ^ 2 +
          qS * (qH + 1) * ε * (∑ j ∈ Finset.range maxAttempts, p_abort ^ j)) := by
  let : MeasurableSpace ((M × Option (Commit × Resp)) ×
    (M × Commit →ₒ Chal).QueryCache × List M) := ⊤
  -- The handlers agree on base queries, and on a signing query they differ by at most the
  -- collision budget at the current cache size.
  have h_run_tv : measureETVDist
      ((simulateQ (hybridBaseImpl (Commit := Commit) (Chal := Chal) M +
        hybridSignImpl M (progSignBody ids M pk sk · maxAttempts)) (adv.main pk)).run (∅, []))
      ((simulateQ (hybridBaseImpl (Commit := Commit) (Chal := Chal) M +
        hybridSignImpl M (realSignBody ids M maxAttempts pk sk)) (adv.main pk)).run (∅, [])) ≤
      ENNReal.ofReal (qS * ε * (qS + 1) / 2 *
          (∑ j ∈ Finset.range maxAttempts, p_abort ^ j) ^ 2 +
          qS * (qH + 1) * ε * (∑ j ∈ Finset.range maxAttempts, p_abort ^ j)) := by
    refine (measureETVDist_simulateQ_run_le_expectedQuerySlack_flagLift _ _ (· matches .inr _)
      (fun s => signCollisionBound ε p_abort maxAttempts (QueryCache.enncard s.1))
      ?_ ?_ (adv.main pk) (queryBudget := qS) ?_ (∅, [])).trans ?_
    · rintro (t' | msg) hc s
      · exact absurd hc (by simp)
      · let : MeasurableSpace (Option (Commit × Resp) ×
          (M × Commit →ₒ Chal).QueryCache × List M) := ⊤
        exact measureETVDist_hybridSignImpl_run_progSignBody_realSignBody_le
          ids M maxAttempts pk sk hGuess hAbort msg s
    · rintro (t' | msg) hnc s
      · rw [QueryImpl.add_apply_inl, QueryImpl.add_apply_inl]
      · exact absurd rfl hnc
    · exact isQueryBoundP_cast_pred (by funext x; rcases x with (_ | _) | _ <;> rfl) (hQ pk).1
    · simp only [signCollisionBound_eq]
      exact (expectedQuerySlack_flagLift_progSignBody_le ids M maxAttempts pk sk hAbort _ _
        (adv.main pk) (hQ pk)).trans (signSlack_le_ofReal_sum_pow qS qH maxAttempts ε p_abort hp₀)
  -- Lift the run-level bound to the games through the shared verification continuation.
  have h_games_tv : measureETVDist
      (hybridExpAtKey ids hr M maxAttempts adv (realSignBody ids M maxAttempts pk sk) pk)
      (hybridExpAtKey ids hr M maxAttempts adv
        (progSignBody ids M pk sk · maxAttempts) pk) ≤
      ENNReal.ofReal (qS * ε * (qS + 1) / 2 *
          (∑ j ∈ Finset.range maxAttempts, p_abort ^ j) ^ 2 +
          qS * (qH + 1) * ε * (∑ j ∈ Finset.range maxAttempts, p_abort ^ j)) := by
    rw [hybridExpAtKey_eq_run_bind, hybridExpAtKey_eq_run_bind, measureETVDist_comm]
    exact le_trans (OracleComp.measureETVDist_bind_right_le _ _ _) h_run_tv
  -- Convert the game-level total-variation bound into the event inequality.
  exact (prEvent_le_prEvent_add_measureETVDist _ _ (· = true) Measurable.of_discrete).trans
    (add_le_add le_rfl h_games_tv)

/-- Hop G₀ → G₁ with the cap-independent geometric estimate for `p_abort < 1`. -/
lemma prEvent_hybridExpAtKey_real_le_prog
    (qS qH : ℕ) (ε p_abort : ℝ) (hp₀ : 0 ≤ p_abort) (hp : p_abort < 1)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound M
      (S' := Option (Commit × Resp)) (oa := adv.main pk) qS qH)
    (pk : Stmt) (sk : Wit)
    (hGuess : ∀ cm : Commit,
      Pr{let x ← Prod.fst <$> ids.commit pk sk}[x = cm] ≤ ENNReal.ofReal ε)
    (hAbort : Pr{let x ← ids.honestExecution pk sk}[x = none] ≤ ENNReal.ofReal p_abort) :
    Pr{let x ← (hybridExpAtKey ids hr M maxAttempts adv
        (realSignBody ids M maxAttempts pk sk) pk)}[x = true] ≤
      Pr{let x ← (hybridExpAtKey ids hr M maxAttempts adv
          (progSignBody ids M pk sk · maxAttempts) pk)}[x = true] +
        ENNReal.ofReal (qS * ε * (qS + 1) / (2 * (1 - p_abort) ^ 2) +
          qS * (qH + 1) * ε / (1 - p_abort)) := by
  refine (prEvent_hybridExpAtKey_real_le_prog_bounded ids hr M maxAttempts adv
    qS qH ε p_abort hp₀ hQ pk sk hGuess hAbort).trans (add_le_add le_rfl ?_)
  set S : ℝ := ∑ j ∈ Finset.range maxAttempts, p_abort ^ j
  have hS₀ : 0 ≤ S := Finset.sum_nonneg fun j _ => pow_nonneg hp₀ j
  rcases le_or_gt 0 ε with hε | hε
  · have hS : S ≤ 1 / (1 - p_abort) := by
      simpa [S, Nat.Ico_zero_eq_range] using geom_sum_Ico_le_of_lt_one (m := 0) hp₀ hp
    refine ENNReal.ofReal_le_ofReal ?_
    calc
      qS * ε * (qS + 1) / 2 * S ^ 2 + qS * (qH + 1) * ε * S
          ≤ qS * ε * (qS + 1) / 2 * (1 / (1 - p_abort)) ^ 2 +
              qS * (qH + 1) * ε * (1 / (1 - p_abort)) := by
            gcongr
      _ = qS * ε * (qS + 1) / (2 * (1 - p_abort) ^ 2) +
          qS * (qH + 1) * ε / (1 - p_abort) := by
            rw [div_pow, one_pow, mul_one_div, mul_one_div, div_div]
  · have hε₁ : qS * ε ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hε.le
    have hε₂ : qS * (qH + 1) * ε ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hε.le
    have h₁ : qS * ε * (qS + 1) / 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hε₁ (by positivity)) (by norm_num)
    rw [ENNReal.ofReal_eq_zero.mpr (add_nonpos
      (mul_nonpos_of_nonpos_of_nonneg h₁ (sq_nonneg S))
      (mul_nonpos_of_nonpos_of_nonneg hε₂ hS₀))]
    exact bot_le

/-- Hop G₁ → G₂ (Prog → Trans) at a fixed key with capped signing. The game stops
programming the random oracle at rejected signing attempts. The ghost cache records
those points and the two games agree until the adversary reads one. The verification
tail agrees by the freshness check and `ghostHybridImpl_preserves_signed_inv`.
The ghost-read bound counts the rejected draws plus one per signing query, using the
geometric sum through exponent `maxAttempts`. -/
lemma prEvent_hybridExpAtKey_prog_le_trans_bounded
    (qS qH : ℕ) (ε p_abort : ℝ) (hp₀ : 0 ≤ p_abort)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound M
      (S' := Option (Commit × Resp)) (oa := adv.main pk) qS qH)
    (pk : Stmt) (sk : Wit)
    (hGuess : ∀ cm : Commit,
      Pr{let x ← Prod.fst <$> ids.commit pk sk}[x = cm] ≤ ENNReal.ofReal ε)
    (hAbort : Pr{let x ← ids.honestExecution pk sk}[x = none] ≤ ENNReal.ofReal p_abort) :
    Pr{let x ← (hybridExpAtKey ids hr M maxAttempts adv
        (progSignBody ids M pk sk · maxAttempts) pk)}[x = true] ≤
      Pr{let x ← (hybridExpAtKey ids hr M maxAttempts adv
          (transSignBody ids M maxAttempts pk sk) pk)}[x = true] +
        ENNReal.ofReal (qS * (qH + 1) * ε *
          (∑ j ∈ Finset.range (maxAttempts + 1), p_abort ^ j)) := by
  classical
  set s₀ : ((M × Commit →ₒ Chal).QueryCache × (M × Commit →ₒ Chal).QueryCache) ×
      List M := ((∅, ∅), []) with hs₀
  set runP := (simulateQ (ghostHybridImpl ids M maxAttempts true pk sk)
    (adv.main pk)).run (s₀, false) with hrunP
  set runT := (simulateQ (ghostHybridImpl ids M maxAttempts false pk sk)
    (adv.main pk)).run (s₀, false) with hrunT
  set gP : (M × Option (Commit × Resp)) × GhostState M Commit Chal → ProbComp Bool :=
    fun z => hybridVerifyCont ids hr M maxAttempts pk
      (z.1, (overlayCache M z.2.1.1.1 z.2.1.1.2, z.2.1.2)) with hgP
  set gT : (M × Option (Commit × Resp)) × GhostState M Commit Chal → ProbComp Bool :=
    fun z => hybridVerifyCont ids hr M maxAttempts pk
      (z.1, (z.2.1.1.1, z.2.1.2)) with hgT
  -- Overlay projection of the instrumented run gives the Prog game.
  have hGP : hybridExpAtKey ids hr M maxAttempts adv
      (progSignBody ids M pk sk · maxAttempts) pk = runP >>= gP := by
    rw [hybridExpAtKey_eq_run_bind]
    have hproj := OracleComp.map_run_simulateQ_eq_of_query_map_eq
      (ghostHybridImpl ids M maxAttempts true pk sk)
      (hybridBaseImpl (Commit := Commit) (Chal := Chal) M +
        hybridSignImpl M (progSignBody ids M pk sk · maxAttempts))
      (fun g : GhostState M Commit Chal => (overlayCache M g.1.1.1 g.1.1.2, g.1.2))
      (ghostHybridImpl_proj_prog ids M maxAttempts pk sk)
      (adv.main pk) (s₀, false)
    have hinit : (overlayCache M ((s₀, false) : GhostState M Commit Chal).1.1.1
          (s₀, false).1.1.2, ((s₀, false) : GhostState M Commit Chal).1.2) =
        ((∅, []) : (M × Commit →ₒ Chal).QueryCache × List M) := by
      simp [hs₀, overlayCache_empty]
    rw [hinit] at hproj
    rw [← hproj, bind_map_left]
    exact bind_congr fun z => rfl
  -- Ghost-forgetting projection of the instrumented run gives the Trans game.
  have hGT : hybridExpAtKey ids hr M maxAttempts adv
      (transSignBody ids M maxAttempts pk sk) pk = runT >>= gT := by
    rw [hybridExpAtKey_eq_run_bind]
    have hproj := OracleComp.map_run_simulateQ_eq_of_query_map_eq
      (ghostHybridImpl ids M maxAttempts false pk sk)
      (hybridBaseImpl (Commit := Commit) (Chal := Chal) M +
        hybridSignImpl M (transSignBody ids M maxAttempts pk sk))
      (fun g : GhostState M Commit Chal => (g.1.1.1, g.1.2))
      (ghostHybridImpl_proj_trans ids M maxAttempts pk sk)
      (adv.main pk) (s₀, false)
    have hinit : ((((s₀, false) : GhostState M Commit Chal).1.1.1,
          ((s₀, false) : GhostState M Commit Chal).1.2)) =
        ((∅, []) : (M × Commit →ₒ Chal).QueryCache × List M) := by
      simp [hs₀]
    rw [hinit] at hproj
    rw [← hproj, bind_map_left]
    exact bind_congr fun z => rfl
  -- Identical-until-bad on the instrumented runs.
  let : MeasurableSpace ((M × Option (Commit × Resp)) × GhostState M Commit Chal) := ⊤
  have h_bad :=
    OracleComp.ProgramLogic.Relational.measureETVDist_simulateQ_run_le_prEvent_bad
      (ghostHybridImpl ids M maxAttempts true pk sk)
      (ghostHybridImpl ids M maxAttempts false pk sk) (fun p => p.2 = true)
      (fun t s hs q => by
        obtain ⟨s, b⟩ := s
        obtain rfl : b = false := by simpa using hs
        exact OracleComp.ProgramLogic.Relational.prEvent_and_not_flag_eq_of_forall_prEvent_eq
          (fun u s' => ghostHybridImpl_agree_good ids M maxAttempts pk sk t s u s') q)
      (ghostHybridImpl_bad_mono ids M maxAttempts true pk sk)
      (ghostHybridImpl_bad_mono ids M maxAttempts false pk sk)
      (adv.main pk) (s₀, false)
  set Pbad := Pr{let z ← runP}[z.2.2 = true] with hPbad
  -- Ghost-domain invariant along the Trans-side run.
  have h_inv : ∀ z ∈ support runT,
      ∀ q : M × Commit, z.2.1.1.2 q ≠ none → q.1 ∈ z.2.1.2 := by
    intro z hz
    exact OracleComp.simulateQ_run_preserves_inv_of_query
      (ghostHybridImpl ids M maxAttempts false pk sk)
      (fun g : GhostState M Commit Chal =>
        ∀ q : M × Commit, g.1.1.2 q ≠ none → q.1 ∈ g.1.2)
      (fun t s hs =>
        ghostHybridImpl_preserves_signed_inv ids M maxAttempts false pk sk t s hs)
      (adv.main pk) (s₀, false) (fun q hq => by simp [hs₀] at hq)
      z hz
  -- The two verification continuations agree on the Trans-side support.
  have h_eqT : Pr{let x ← runT >>= gP}[x = true] = Pr{let x ← runT >>= gT}[x = true] := by
    rw [OracleComp.prEvent_bind_eq_tsum, OracleComp.prEvent_bind_eq_tsum]
    refine tsum_congr fun z => ?_
    by_cases hz : z ∈ support runT
    · congr 1
      by_cases hmem : z.1.1 ∈ z.2.1.2
      · rw [hgP, hgT]
        rw [prEvent_true_hybridVerifyCont_of_mem ids hr M maxAttempts pk
            z.1 _ z.2.1.2 hmem,
          prEvent_true_hybridVerifyCont_of_mem ids hr M maxAttempts pk
            z.1 _ z.2.1.2 hmem]
      · have hagree : ∀ w : Commit,
            overlayCache M z.2.1.1.1 z.2.1.1.2 (z.1.1, w) = z.2.1.1.1 (z.1.1, w) := by
          intro w
          refine overlayCache_apply_ghost_none (M := M) _ ?_
          by_contra hne
          exact hmem (h_inv z hz (z.1.1, w) hne)
        rw [hgP, hgT]
        exact congrArg (fun x => Pr{let y ← x}[y = true])
          (hybridVerifyCont_cache_congr ids hr M maxAttempts pk z.1 _ _ z.2.1.2 hagree)
    · simp [prEvent_eq_zero_of_not_mem_support _ hz]
  -- Combine: the total-variation budget plus the collision charge.
  have h_tv : measureETVDist (runP >>= gP) (runT >>= gP) ≤ Pbad :=
    le_trans (OracleComp.measureETVDist_bind_right_le runP runT gP) h_bad
  have h_badBound : Pbad ≤ ENNReal.ofReal (qS * (qH + 1) * ε *
      (∑ j ∈ Finset.range (maxAttempts + 1), p_abort ^ j)) :=
    prEvent_ghostRead_bad_le_bounded ids hr M maxAttempts adv qS qH ε p_abort hp₀ hQ pk sk
      hGuess hAbort
  calc Pr{let x ← (hybridExpAtKey ids hr M maxAttempts adv
        (progSignBody ids M pk sk · maxAttempts) pk)}[x = true]
      = Pr{let x ← runP >>= gP}[x = true] := by rw [hGP]
    _ ≤ Pr{let x ← runT >>= gP}[x = true] + measureETVDist (runP >>= gP) (runT >>= gP) :=
        prEvent_le_prEvent_add_measureETVDist _ _ (· = true) Measurable.of_discrete
    _ ≤ Pr{let x ← runT >>= gT}[x = true] + Pbad := by
        rw [h_eqT]
        exact add_le_add le_rfl h_tv
    _ ≤ Pr{let x ← (hybridExpAtKey ids hr M maxAttempts adv
          (transSignBody ids M maxAttempts pk sk) pk)}[x = true] +
        ENNReal.ofReal (qS * (qH + 1) * ε *
          (∑ j ∈ Finset.range (maxAttempts + 1), p_abort ^ j)) := by
        rw [hGT]
        exact add_le_add le_rfl h_badBound

/-- Hop G₁ → G₂ with the cap-independent geometric estimate for `p_abort < 1`. -/
lemma prEvent_hybridExpAtKey_prog_le_trans
    (qS qH : ℕ) (ε p_abort : ℝ) (hp₀ : 0 ≤ p_abort) (hp : p_abort < 1) (hε : 0 ≤ ε)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound M
      (S' := Option (Commit × Resp)) (oa := adv.main pk) qS qH)
    (pk : Stmt) (sk : Wit)
    (hGuess : ∀ cm : Commit,
      Pr{let x ← Prod.fst <$> ids.commit pk sk}[x = cm] ≤ ENNReal.ofReal ε)
    (hAbort : Pr{let x ← ids.honestExecution pk sk}[x = none] ≤ ENNReal.ofReal p_abort) :
    Pr{let x ← (hybridExpAtKey ids hr M maxAttempts adv
        (progSignBody ids M pk sk · maxAttempts) pk)}[x = true] ≤
      Pr{let x ← (hybridExpAtKey ids hr M maxAttempts adv
          (transSignBody ids M maxAttempts pk sk) pk)}[x = true] +
        ENNReal.ofReal (qS * (qH + 1) * ε / (1 - p_abort)) := by
  refine (prEvent_hybridExpAtKey_prog_le_trans_bounded ids hr M maxAttempts adv
    qS qH ε p_abort hp₀ hQ pk sk hGuess hAbort).trans (add_le_add le_rfl ?_)
  rw [div_eq_mul_one_div]
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left
      (by simpa [Nat.Ico_zero_eq_range] using
          geom_sum_Ico_le_of_lt_one (m := 0) hp₀ hp) (by positivity))

/-- Hop G₂ → G₃ (Trans → Sim) at a fixed key with capped signing. Replacing each
honest attempt by the HVZK simulator costs at most `ζ_zk` in total variation.
`measureTVDist_run_transSignBody_simSignBody_le` charges that error only when the
capped loop reaches the attempt, and the run incurs the resulting bound at most
`qS` times. -/
lemma prEvent_hybridExpAtKey_trans_le_sim_bounded
    (ζ_zk : ℝ) (hζ : 0 ≤ ζ_zk)
    (qS qH : ℕ) (p_abort : ℝ) (hp₀ : 0 ≤ p_abort)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound M
      (S' := Option (Commit × Resp)) (oa := adv.main pk) qS qH)
    (pk : Stmt) (sk : Wit)
    (hzk : letI : MeasurableSpace (Option (Commit × Chal × Resp)) := ⊤
      measureETVDist (ids.honestExecution pk sk) (sim pk) ≤ ENNReal.ofReal ζ_zk)
    (hAbort : Pr{let x ← ids.honestExecution pk sk}[x = none] ≤ ENNReal.ofReal p_abort) :
    Pr{let x ← (hybridExpAtKey ids hr M maxAttempts adv
        (transSignBody ids M maxAttempts pk sk) pk)}[x = true] ≤
      Pr{let x ← (hybridExpAtKey ids hr M maxAttempts adv
          (simSignBody M maxAttempts sim pk sk) pk)}[x = true] +
        ENNReal.ofReal (qS * ζ_zk * (∑ j ∈ Finset.range maxAttempts, p_abort ^ j)) := by
  set ε : ℝ := ζ_zk * ∑ j ∈ Finset.range maxAttempts, p_abort ^ j with hε_def
  have hε_nonneg : 0 ≤ ε :=
    mul_nonneg hζ (Finset.sum_nonneg fun j _ => pow_nonneg hp₀ j)
  -- The honest abort bound, in real form.
  have hq_toReal : Pr{let x ← ids.honestExecution pk sk}[x = none].toReal ≤ p_abort := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hAbort
    rwa [ENNReal.toReal_ofReal hp₀] at h
  -- Per-signing-query step bound, uniform over the hybrid state.
  have h_step : ∀ (msg : M) (s : (M × Commit →ₒ Chal).QueryCache × List M),
      letI : MeasurableSpace (Option (Commit × Resp) ×
        ((M × Commit →ₒ Chal).QueryCache × List M)) := ⊤
      measureETVDist ((hybridSignImpl M (transSignBody ids M maxAttempts pk sk) msg).run s)
        ((hybridSignImpl M (simSignBody M maxAttempts sim pk sk) msg).run s) ≤
          ENNReal.ofReal ε := by
    intro msg s
    let : MeasurableSpace (Option (Commit × Resp) ×
      ((M × Commit →ₒ Chal).QueryCache × List M)) := ⊤
    let : MeasurableSpace (Option (Commit × Resp) × (M × Commit →ₒ Chal).QueryCache) := ⊤
    have hrun : ∀ (body : M → StateT ((M × Commit →ₒ Chal).QueryCache) ProbComp
        (Option (Commit × Resp))),
        (hybridSignImpl M body msg).run s =
          (fun (ac : Option (Commit × Resp) × (M × Commit →ₒ Chal).QueryCache) =>
            (ac.1, (ac.2, msg :: s.2))) <$> (body msg).run s.1 := by
      intro body
      rfl
    rw [hrun, hrun]
    refine (measureETVDist_map_le
      (β := Option (Commit × Resp) × ((M × Commit →ₒ Chal).QueryCache × List M)) _ _ _
      Measurable.of_discrete).trans ?_
    rw [ENNReal.le_ofReal_iff_toReal_le (measureETVDist_ne_top _ _) hε_nonneg,
      ← measureTVDist_eq_toReal_measureETVDist]
    exact measureTVDist_run_transSignBody_simSignBody_le ids M maxAttempts sim pk sk msg
      hζ hzk hq_toReal hp₀ s.1
  -- Accumulate the per-query budget across the `qS` signing queries of the run.
  let : MeasurableSpace ((M × Option (Commit × Resp)) ×
    ((M × Commit →ₒ Chal).QueryCache × List M)) := ⊤
  have h_run : measureETVDist
      (StateT.run (simulateQ
        (hybridBaseImpl (Commit := Commit) (Chal := Chal) M +
          hybridSignImpl M (transSignBody ids M maxAttempts pk sk)) (adv.main pk)) (∅, []))
      (StateT.run (simulateQ
        (hybridBaseImpl (Commit := Commit) (Chal := Chal) M +
          hybridSignImpl M (simSignBody M maxAttempts sim pk sk)) (adv.main pk)) (∅, []))
        ≤ qS * ENNReal.ofReal ε := by
    refine OracleComp.ProgramLogic.Relational.measureETVDist_simulateQ_run_le_queryBoundP_mul
      _ _ (· matches .inr _) ?_ ?_ (adv.main pk) (hQ pk).1 (∅, [])
    · rintro (t | msg) hSt s
      · simp at hSt
      · simpa only [OracleSpec.add_apply_inl, OracleSpec.add_apply_inr,
          QueryImpl.add_apply_inr] using h_step msg s
    · rintro (t | msg) hSt s
      · simp only [QueryImpl.add_apply_inl]
      · simp at hSt
  -- The verification continuation is shared, so the games inherit the run-level bound.
  have h_tv_games : measureETVDist
      (hybridExpAtKey ids hr M maxAttempts adv (transSignBody ids M maxAttempts pk sk) pk)
      (hybridExpAtKey ids hr M maxAttempts adv (simSignBody M maxAttempts sim pk sk) pk)
        ≤ qS * ENNReal.ofReal ε := by
    refine le_trans ?_ h_run
    simp only [hybridExpAtKey]
    exact OracleComp.measureETVDist_bind_right_le _ _ _
  calc Pr{let x ← (hybridExpAtKey ids hr M maxAttempts adv
        (transSignBody ids M maxAttempts pk sk) pk)}[x = true]
      ≤ Pr{let x ← (hybridExpAtKey ids hr M maxAttempts adv
          (simSignBody M maxAttempts sim pk sk) pk)}[x = true] +
        measureETVDist
          (hybridExpAtKey ids hr M maxAttempts adv (transSignBody ids M maxAttempts pk sk) pk)
          (hybridExpAtKey ids hr M maxAttempts adv (simSignBody M maxAttempts sim pk sk) pk) :=
        prEvent_le_prEvent_add_measureETVDist _ _ (· = true) Measurable.of_discrete
    _ ≤ Pr{let x ← (hybridExpAtKey ids hr M maxAttempts adv
          (simSignBody M maxAttempts sim pk sk) pk)}[x = true] +
          ENNReal.ofReal (qS * ζ_zk * (∑ j ∈ Finset.range maxAttempts, p_abort ^ j)) := by
        refine add_le_add le_rfl (h_tv_games.trans ?_)
        rw [← ENNReal.ofReal_natCast qS, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          hε_def, mul_assoc]

/-- Hop G₂ → G₃ with the cap-independent geometric estimate for `p_abort < 1`. -/
lemma prEvent_hybridExpAtKey_trans_le_sim
    (ζ_zk : ℝ) (hζ : 0 ≤ ζ_zk)
    (qS qH : ℕ) (p_abort : ℝ) (hp₀ : 0 ≤ p_abort) (hp : p_abort < 1)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound M
      (S' := Option (Commit × Resp)) (oa := adv.main pk) qS qH)
    (pk : Stmt) (sk : Wit)
    (hzk : letI : MeasurableSpace (Option (Commit × Chal × Resp)) := ⊤
      measureETVDist (ids.honestExecution pk sk) (sim pk) ≤ ENNReal.ofReal ζ_zk)
    (hAbort : Pr{let x ← ids.honestExecution pk sk}[x = none] ≤ ENNReal.ofReal p_abort) :
    Pr{let x ← (hybridExpAtKey ids hr M maxAttempts adv
        (transSignBody ids M maxAttempts pk sk) pk)}[x = true] ≤
      Pr{let x ← (hybridExpAtKey ids hr M maxAttempts adv
          (simSignBody M maxAttempts sim pk sk) pk)}[x = true] +
        ENNReal.ofReal (qS * ζ_zk / (1 - p_abort)) := by
  refine (prEvent_hybridExpAtKey_trans_le_sim_bounded ids hr M maxAttempts sim adv ζ_zk hζ
    qS qH p_abort hp₀ hQ pk sk hzk hAbort).trans (add_le_add le_rfl ?_)
  rw [div_eq_mul_one_div]
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left
      (by simpa [Nat.Ico_zero_eq_range] using
          geom_sum_Ico_le_of_lt_one (m := 0) hp₀ hp) (by positivity))

end scaffold

end EUF_CMA

end FiatShamirWithAbort
