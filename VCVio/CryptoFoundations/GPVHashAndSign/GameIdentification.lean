/-
Copyright (c) 2026 Quang Dao, Oleksandr Vovkotrub. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Oleksandr Vovkotrub
-/

module

public import VCVio.CryptoFoundations.GPVHashAndSign.CombinedHandler

/-! # GPV Hash-and-Sign: Game Identification

The cross-monad WriterT-log to signed-set run reconstruction, the verify-Bool
games on the freshness-tracking vehicle, the state-threading bridge from the
runtime to the bare random oracle, the sign-then-hash hop up to the
programming bad event, and the Step-1 wiring toward the headline bounds.
-/

public section

open OracleComp OracleSpec ENNReal OracleComp.ProgramLogic.Relational

namespace GPVHashAndSign

variable {PK SK Domain Range : Type}
  {p : PK → SK → Bool}
  [DecidableEq Range] [SampleableType Range]
  (psf : PreimageSampleableFunction PK SK Domain Range)
  (hr : GenerableRelation PK SK p)
  (M Salt : Type) [DecidableEq M] [DecidableEq Salt] [SampleableType Salt] [Fintype Salt]

/-! ### Cross-monad WriterT-log → signed-set reconstruction

The unforgeability experiment runs the adversary under the WriterT signing-log handler stack
`baseW + signingOracle pk sk` (logging each signing query) inside the runtime's
`withStateOracle randomOracle ∅` bundle, and its winning Bool reads the freshness mask
`!log.wasQueried msg` off the WriterT log.  The freshness vehicle `gpvRealImplFresh` instead
threads a `Finset M` signed-set through the random-oracle `StateT QueryCache ProbComp` surface.
The lemmas in this block reconstruct the WriterT log as that signed-set, identifying the two runs
across the WriterT/StateT monad divide.  The route: fuse the inner WriterT pass
with the outer cache simulation (`writerTMapBase`), replay the WriterT log into a `StateT (List M)`
input log (`appendInputLog`), flatten the nested `StateT` (`flattenStateT`), and project the
flattened handler onto `gpvRealImplFresh` with the signed-set reconstructed as the logged messages'
`toFinset`. -/

/-- **The fused real WriterT handler over the random-oracle cache.** The signing handler of the
unforgeability experiment, with the public/random-oracle base simulated by the runtime's
`withStateOracle` interpreter (`outerLift + randomOracle` over `StateT QueryCache ProbComp`).  This
is the fused `writerTMapBase` form of the signing-log handler: it equals
`baseW + withLogging signBody`, where `signBody msg = gpvRealImpl … (Sum.inr msg)` is the real GPV
signing body run on the cache (`gpvOuter_writerTMapBase_implW`). -/
@[expose] noncomputable def gpvOuter :
    QueryImpl (unifSpec + (Salt × M →ₒ Range))
      (StateT ((Salt × M →ₒ Range).QueryCache) ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT ((Salt × M →ₒ Range).QueryCache) ProbComp) +
    (randomOracle : QueryImpl (Salt × M →ₒ Range)
      (StateT ((Salt × M →ₒ Range).QueryCache) ProbComp))

omit [Fintype Salt] in
/-- **`gpvRealImpl` is `gpvOuter ∘ₛ realGameRunImplNoLog`.** Restates the definition of
`gpvRealImpl` in terms of the named base handler `gpvOuter`. -/
lemma gpvRealImpl_eq_compose (pk : PK) (sk : SK) :
    gpvRealImpl psf hr M Salt pk sk =
      (gpvOuter M Salt ∘ₛ realGameRunImplNoLog psf hr M Salt pk sk) := rfl

omit [Fintype Salt] in
/-- **The base (non-signing) step of `gpvRealImpl` is `gpvOuter`.** On a public/random-oracle
query `Sum.inl q`, the composed real handler re-emits the query through `realGameRunImplNoLog`
(`= query q`) and the `gpvOuter` simulation answers it, so `gpvRealImpl … (Sum.inl q) = gpvOuter q`.
-/
lemma gpvRealImpl_inl_eq_gpvOuter (pk : PK) (sk : SK)
    (q : (unifSpec + (Salt × M →ₒ Range)).Domain) :
    gpvRealImpl psf hr M Salt pk sk (Sum.inl q) = gpvOuter M Salt q :=
  simulateQ_spec_query (gpvOuter M Salt) q

open Classical in
omit [Fintype Salt] in
/-- **Handler fusion: the fused WriterT stack is `baseW + withLogging signBody`.** Pushing the
runtime's `withStateOracle` interpreter `gpvOuter` through the base monad of the unforgeability
experiment's WriterT handler stack `baseW + signingOracle pk sk` (via `writerTMapBase`) yields the
WriterT handler `baseW' + withLogging signBody` over `StateT QueryCache ProbComp`, where the
public/random-oracle base re-emits its query through the cache (`baseW'`) and the signing body is
the real GPV signing computation run on the cache (`signBody msg = gpvRealImpl … (Sum.inr msg)`).
-/
lemma gpvOuter_writerTMapBase_implW (pk : PK) (sk : SK) :
    (gpvOuter M Salt).writerTMapBase
        ((HasQuery.toQueryImpl (spec := unifSpec + (Salt × M →ₒ Range))
          (m := OracleComp (unifSpec + (Salt × M →ₒ Range)))).liftTarget
            (WriterT (QueryLog (M →ₒ (Salt × Domain)))
              (OracleComp (unifSpec + (Salt × M →ₒ Range)))) +
          (GPVHashAndSign (m := OracleComp (unifSpec + (Salt × M →ₒ Range)))
            psf hr M Salt).signingOracle pk sk) =
      (gpvOuter M Salt).liftTarget
          (WriterT (QueryLog (M →ₒ (Salt × Domain)))
            (StateT ((Salt × M →ₒ Range).QueryCache) ProbComp)) +
        QueryImpl.withLogging
          (⟨fun msg => gpvRealImpl psf hr M Salt pk sk (Sum.inr msg)⟩ :
            QueryImpl (M →ₒ (Salt × Domain))
              (StateT ((Salt × M →ₒ Range).QueryCache) ProbComp)) := by
  ext t : 1
  rcases t with bq | sq
  · rfl
  · -- `gpvRealImpl … (Sum.inr sq)` is the simulation of the signing body by `gpvOuter`, which
    -- commutes with the bind that appends the log entry.
    ext s
    simp [QueryImpl.writerTMapBase, SignatureAlg.signingOracle, GPVHashAndSign, gpvRealImpl,
      gpvOuter, QueryImpl.compose, realGameRunImplNoLog]

omit [Fintype Salt] in
/-- **Per-query state-projection of the flattened append-log handler onto `gpvRealImplFresh`.**
The flattened `StateT (List M × QueryCache)` handler — the lifted public/random-oracle base plus the
`appendInputLog`-instrumented GPV signing body `gpvRealImpl … (Sum.inr ·)` — projects, under
`proj (l, c) = (c, l.toFinset)`, onto the freshness vehicle `gpvRealImplFresh` step by step.  On a
non-signing query both leave the signed-set untouched and evolve the cache through `gpvRealImpl`; on
a signing query `appendInputLog` appends `msg` to the list (`l ++ [msg]`) while `gpvRealImplFresh`
inserts it into the signed-set, reconciled by `(l ++ [msg]).toFinset = insert msg l.toFinset` (the
list-order is invisible to the `Finset`).  This is the per-query hypothesis of the state-projection
transport `map_run_simulateQ_eq_of_query_map_eq`. -/
lemma flattenAppendLog_proj_gpvRealImplFresh (pk : PK) (sk : SK)
    (t : ((unifSpec + (Salt × M →ₒ Range)) + (M →ₒ (Salt × Domain))).Domain)
    (s : List M × (Salt × M →ₒ Range).QueryCache) :
    Prod.map id (fun s : List M × (Salt × M →ₒ Range).QueryCache => (s.2, s.1.toFinset)) <$>
        ((((gpvOuter M Salt).liftTarget
              (StateT (List M) (StateT ((Salt × M →ₒ Range).QueryCache) ProbComp))) +
            QueryImpl.appendInputLog
              (⟨fun msg => gpvRealImpl psf hr M Salt pk sk (Sum.inr msg)⟩ :
                QueryImpl (M →ₒ (Salt × Domain))
                  (StateT ((Salt × M →ₒ Range).QueryCache) ProbComp))).flattenStateT t).run s =
      (gpvRealImplFresh psf hr M Salt pk sk t).run (s.2, s.1.toFinset) := by
  obtain ⟨l, c⟩ := s
  cases t with
  | inl q =>
      -- The list is untouched, and both sides run the same base step `gpvOuter q` on the cache.
      rw [gpvRealImplFresh_run_inl, gpvRealImpl_inl_eq_gpvOuter]
      simp [QueryImpl.flattenStateT_apply, StateT.run_monadLift, Prod.map]
  | inr msg =>
      -- `appendInputLog` appends `msg` to the list, and `gpvRealImplFresh` inserts it into the
      -- signed-set.
      trans (fun a => (a.1, a.2, insert msg l.toFinset)) <$>
        (gpvRealImpl psf hr M Salt pk sk (Sum.inr msg)).run c
      · simp [QueryImpl.flattenStateT_apply, StateT.run_monadLift, Prod.map]
      · rw [gpvRealImplFresh_run_inr, gpvRealImpl_run_sign]
        simp only [map_bind, map_pure]

omit [Fintype Salt] in
/-- **Cross-monad WriterT-log → signed-set run reconstruction.** Running `oa` under the
unforgeability experiment's WriterT signing-log handler stack `baseW + signingOracle pk sk`, then
interpreting its base random-oracle queries through the runtime's `withStateOracle` cache
(`gpvOuter`) and mapping the result to `(output, (log.map fst).toFinset, cache)`, coincides with the
freshness vehicle `gpvRealImplFresh` run started from `(∅, ∅), false`, projected to drop the passive
collision flag.

This is the kernel of the freshness game identification: it identifies the WriterT signing
log of `unforgeableExperiment` with the `Finset M` signed-set carried by `gpvRealImplFresh`, across
the WriterT/StateT monad divide.  The proof chains the reconstruction pieces:
`simulateQ_writerTMapBase_run` + `gpvOuter_writerTMapBase_implW` (fuse the inner WriterT pass with
the outer cache simulation into `baseW' + withLogging signBody`),
`map_run_withLogging_inputs_eq_run_appendInputLog` (replay the WriterT log into a `StateT (List M)`
input log, `initialInputs = []`), `simulateQ_flattenStateT_run` (flatten the nested `StateT`), and
`flattenAppendLog_proj_gpvRealImplFresh` via `map_run_simulateQ_eq_of_query_map_eq` (project onto
`gpvRealImplFresh`, the signed-set reconstructed as the logged messages' `toFinset`). -/
lemma map_simulateQ_gpvOuter_writerLog_eq_gpvRealImplFresh (pk : PK) (sk : SK) {β : Type}
    (oa : OracleComp ((unifSpec + (Salt × M →ₒ Range)) + (M →ₒ (Salt × Domain))) β) :
    (fun z : (β × QueryLog (M →ₒ (Salt × Domain))) × (Salt × M →ₒ Range).QueryCache =>
        (z.1.1, z.2, (z.1.2.map (fun e => e.1)).toFinset)) <$>
        (simulateQ (gpvOuter M Salt)
          ((simulateQ
              ((HasQuery.toQueryImpl (spec := unifSpec + (Salt × M →ₒ Range))
                (m := OracleComp (unifSpec + (Salt × M →ₒ Range)))).liftTarget
                  (WriterT (QueryLog (M →ₒ (Salt × Domain)))
                    (OracleComp (unifSpec + (Salt × M →ₒ Range)))) +
                (GPVHashAndSign (m := OracleComp (unifSpec + (Salt × M →ₒ Range)))
                  psf hr M Salt).signingOracle pk sk)
              oa).run)).run (∅ : (Salt × M →ₒ Range).QueryCache)
      = (fun z : β × ((Salt × M →ₒ Range).QueryCache × Finset M) =>
          (z.1, z.2.1, z.2.2)) <$>
        (simulateQ (gpvRealImplFresh psf hr M Salt pk sk) oa).run
          ((∅ : (Salt × M →ₒ Range).QueryCache), (∅ : Finset M)) := by
  classical
  -- The fused base `gpvOuter.liftTarget (WriterT …)` is `(HasQuery.toQueryImpl).liftTarget` for the
  -- `HasQuery` instance `gpvOuter.toHasQuery`; provide it so the replay lemma's `baseW` matches.
  let hq : HasQuery (unifSpec + (Salt × M →ₒ Range))
      (StateT ((Salt × M →ₒ Range).QueryCache) ProbComp) := (gpvOuter M Salt).toHasQuery
  -- (1) Fuse the inner WriterT pass with the outer cache simulation `gpvOuter` via
  -- `writerTMapBase`, and rewrite the fused handler as `baseW' + withLogging signBody`.
  rw [QueryImpl.simulateQ_writerTMapBase_run, gpvOuter_writerTMapBase_implW]
  -- (2) Replay the WriterT log into a `StateT (List M)` input log starting from `[]`.
  have hreplay := QueryImpl.map_run_withLogging_inputs_eq_run_appendInputLog
    (spec₀ := unifSpec + (Salt × M →ₒ Range)) (loggedSpec := M →ₒ (Salt × Domain))
    (m₀ := StateT ((Salt × M →ₒ Range).QueryCache) ProbComp)
    ⟨fun msg => gpvRealImpl psf hr M Salt pk sk (Sum.inr msg)⟩ oa ([] : List M)
  simp only [List.nil_append] at hreplay
  -- Apply the run, flatten the nested `StateT (List M) (StateT cache)`, and project to
  -- `gpvRealImplFresh` via the per-query `hmatch`.
  have hflatten := OracleComp.simulateQ_flattenStateT_run
    ((gpvOuter M Salt).liftTarget
        (StateT (List M) (StateT ((Salt × M →ₒ Range).QueryCache) ProbComp)) +
      QueryImpl.appendInputLog
        (⟨fun msg => gpvRealImpl psf hr M Salt pk sk (Sum.inr msg)⟩ :
          QueryImpl (M →ₒ (Salt × Domain))
            (StateT ((Salt × M →ₒ Range).QueryCache) ProbComp)))
    oa ([] : List M) (∅ : (Salt × M →ₒ Range).QueryCache)
  have hflat := OracleComp.map_run_simulateQ_eq_of_query_map_eq
    (((gpvOuter M Salt).liftTarget
        (StateT (List M) (StateT ((Salt × M →ₒ Range).QueryCache) ProbComp)) +
      QueryImpl.appendInputLog
        (⟨fun msg => gpvRealImpl psf hr M Salt pk sk (Sum.inr msg)⟩ :
          QueryImpl (M →ₒ (Salt × Domain))
            (StateT ((Salt × M →ₒ Range).QueryCache) ProbComp))).flattenStateT)
    (gpvRealImplFresh psf hr M Salt pk sk)
    (fun s : List M × (Salt × M →ₒ Range).QueryCache => (s.2, s.1.toFinset))
    (flattenAppendLog_proj_gpvRealImplFresh psf hr M Salt pk sk) oa
    (([], ∅) : List M × (Salt × M →ₒ Range).QueryCache)
  -- Rewrite the RHS `gpvRealImplFresh` run via `hflat` (the state-projection of the flattened
  -- append-log run), then `hflatten` (flatten = nested run) and `hreplay` (WriterT log → input
  -- list), reducing both sides to the same base computation; the three maps compose pointwise.
  simp only [List.toFinset_nil] at hflat
  rw [← hflat, Functor.map_map, hflatten]
  -- The fused base `HasQuery.toQueryImpl` (for the instance `hq := gpvOuter.toHasQuery`) is exactly
  -- `gpvOuter`, so the replay lemma's base matches the flattened run's base.
  have hbase : (@HasQuery.toQueryImpl _ (unifSpec + (Salt × M →ₒ Range))
      (StateT ((Salt × M →ₒ Range).QueryCache) ProbComp) hq) = gpvOuter M Salt := rfl
  -- The flattened nested run (RHS, via `hflat`/`hflatten`) and the replayed WriterT-log input-list
  -- run (`hreplay`, applied at the cache `∅`) are the same base computation; the maps compose.
  have hreplay' := congrArg
    (fun (g : StateT ((Salt × M →ₒ Range).QueryCache) ProbComp _) => g.run ∅) hreplay
  simp only [StateT.run_map, hbase] at hreplay'
  rw [← hreplay']
  simp only [bind_pure_comp, Functor.map_map, Prod.map, id_eq]

/-! ### Verify-Bool games on the freshness-tracking vehicle

The verification read `gpvVerifyRead` recomputes the random-oracle value at the forged `(r, msg)`
and checks `eval pk s = c ∧ isShort s` — the GPV `verify` body, phrased over the sum spec as a
single random-oracle query (zero signing queries).  Appended after `adv.main pk` on the
freshness-tracking vehicle, it reads against the *shared* random-oracle cache (so a forgery on a
cached programmed point is observed) and the resulting state still carries the signed-set, so the
winning Bool can apply the EUF-CMA freshness mask (the forged message not being among the signed
messages).  These are the two
`ProbComp Bool` games the fresh verify-Bool coupling
`gpv_measureTVDist_orig_verify_fresh_le_collisionBound` relates within `collisionBound`. -/

/-- **GPV verification read (sum-spec, signing-free).** On a forgery `out = (msg, (r, s))`, query
the random oracle at `(r, msg)` and return `eval pk s = c ∧ isShort s` — the `verify` body of the
GPV scheme phrased as a single random-oracle query into the sum spec.  It issues exactly one
random-oracle query and *no* signing query, so it is a valid signing-free continuation for the
verify-Bool coupling. -/
@[expose] def gpvVerifyRead (pk : PK) (out : M × (Salt × Domain)) :
    OracleComp ((unifSpec + (Salt × M →ₒ Range)) + (M →ₒ (Salt × Domain))) Bool :=
  let (msg, (r, s)) := out
  (liftM (((unifSpec + (Salt × M →ₒ Range)) + (M →ₒ (Salt × Domain))).query
      (Sum.inl (Sum.inr (r, msg)))) : OracleComp _ Range) >>= fun c =>
    pure (decide (psf.eval pk s = c) && psf.isShort s)

omit [SampleableType Range] [DecidableEq M] [DecidableEq Salt] [SampleableType Salt]
  [Fintype Salt] in
/-- **`gpvVerifyRead` is signing-free.** The verification read issues a single random-oracle query
(an `.inl (.inr _)` index) and no signing query, so it satisfies the signing-free query bound
`IsQueryBoundP (· matches .inr _) 0` required by the verify-Bool coupling. -/
lemma gpvVerifyRead_no_sign (pk : PK) (out : M × (Salt × Domain)) :
    (gpvVerifyRead psf M Salt pk out).IsQueryBoundP (· matches .inr _) 0 := by
  simp only [gpvVerifyRead, bind_pure_comp, OracleComp.isQueryBoundP_map_iff]
  exact (OracleComp.isQueryBoundP_query_iff _ _ 0).2 (by simp)

open Classical in
/-- **Real verify-Bool game on the freshness-tracking vehicle.** The adversary's main computation
followed by the verification read, simulated on the *real* fresh flag handler from the empty cache,
empty signed-set, and unset flag; the winning Bool combines the verification result `z.1.2` with the
EUF-CMA freshness mask `z.1.1.1 ∉ z.2.1.2` (the forged message is not among the signed messages). -/
@[expose] noncomputable def realGameVerifyFresh
    (adv : SignatureAlg.UnforgeableAdversary
      (GPVHashAndSign (m := OracleComp (unifSpec + (Salt × M →ₒ Range))) psf hr M Salt))
    (pk : PK) (sk : SK) : ProbComp Bool :=
  (fun z : ((M × (Salt × Domain)) × Bool) ×
        (((Salt × M →ₒ Range).QueryCache × Finset M) × Bool) =>
        decide (z.1.1.1 ∉ z.2.1.2) && z.1.2) <$>
      (simulateQ (gpvRealImplFlagFresh psf hr M Salt pk sk)
        (adv.main pk >>= fun out =>
          (fun v => (out, v)) <$> gpvVerifyRead psf M Salt pk out)).run
        (((∅ : (Salt × M →ₒ Range).QueryCache), (∅ : Finset M)), false)

open Classical in
/-- **Programmed verify-Bool game on the freshness-tracking vehicle.** The programmed dual of
`realGameVerifyFresh`: the same adversary-plus-verification computation simulated on the
*programmed* fresh flag handler. -/
@[expose] noncomputable def progGameVerifyFresh
    (adv : SignatureAlg.UnforgeableAdversary
      (GPVHashAndSign (m := OracleComp (unifSpec + (Salt × M →ₒ Range))) psf hr M Salt))
    (domainSample : PK → ProbComp Domain) (pk : PK) : ProbComp Bool :=
  (fun z : ((M × (Salt × Domain)) × Bool) ×
        (((Salt × M →ₒ Range).QueryCache × Finset M) × Bool) =>
        decide (z.1.1.1 ∉ z.2.1.2) && z.1.2) <$>
      (simulateQ (progGameRunImplNoRecFlagFresh psf M Salt domainSample pk)
        (adv.main pk >>= fun out =>
          (fun v => (out, v)) <$> gpvVerifyRead psf M Salt pk out)).run
        (((∅ : (Salt × M →ₒ Range).QueryCache), (∅ : Finset M)), false)

omit [SampleableType Range] [DecidableEq M] [DecidableEq Salt] [SampleableType Salt]
  [Fintype Salt] in
/-- **The verification continuation is signing-free.** The freshness-game continuation
`fun out => (out, ·) <$> gpvVerifyRead pk out` issues exactly one random-oracle read (inside
`gpvVerifyRead`) and *no* signing query, so it meets the signing-free query bound
`IsQueryBoundP (· matches .inr _) 0` required by the fresh verify-Bool coupling. -/
lemma gpvVerifyKont_no_sign (pk : PK) (out : M × (Salt × Domain)) :
    ((fun v => (out, v)) <$> gpvVerifyRead psf M Salt pk out).IsQueryBoundP
      (· matches .inr _) 0 :=
  (OracleComp.isQueryBoundP_map_iff _ _ 0).2 (gpvVerifyRead_no_sign psf M Salt pk out)

/-- **Freshness-mask reconstruction bridge.** The EUF-CMA freshness check
`!log.wasQueried msg`, reading the WriterT signing log, equals the freshness predicate
`decide (msg ∉ (log.map fst).toFinset)` reading the signed-set reconstructed from the log: the
message is fresh iff it is not among the logged signing inputs. This is the pointwise identity that
lets the WriterT-log-keyed mask of the unforgeability experiment be read off the `Finset M`
signed-set carried by `gpvRealImplFlagFresh`. -/
lemma not_wasQueried_eq_decide_not_mem_toFinset {κ : Type} {spec : OracleSpec κ}
    [DecidableEq κ] (log : QueryLog spec) (t : spec.Domain) :
    (!log.wasQueried t) = decide (t ∉ (log.map (fun e => e.1)).toFinset) := by
  simp [QueryLog.wasQueried_eq_decide_mem_map_fst]

/-- **Coupling hop (b) on the freshness-tracking verify-Bool games.** The real freshness verify-Bool
game's success probability is bounded by the programmed one plus `collisionBound`.

This is the bool-valued, data-processed shadow of the fresh verify-Bool coupling
`gpv_measureTVDist_orig_verify_fresh_le_collisionBound`: both `realGameVerifyFresh` and
`progGameVerifyFresh` are the *same* `decide (·.1.1.1 ∉ ·.2.1.2) && ·.1.2`-map of the two
vehicle runs of `adv.main pk >>= verify` on the real / programmed fresh flag handlers, so the
total-variation contraction `measureETVDist_map_le` reduces their bool TV to the run-level TV, which
the fresh coupling (with the signing-free verification continuation, `gpvVerifyKont_no_sign`)
bounds by `collisionBound`.  The event bound `prEvent_le_prEvent_add_measureETVDist` turns this
distance into the inequality between the two success probabilities. -/
theorem gpv_realGameVerifyFresh_le_progGameVerifyFresh_add_collisionBound
    [Nonempty Salt]
    (pk : PK) (sk : SK)
    (adv : SignatureAlg.UnforgeableAdversary
      (GPVHashAndSign (m := OracleComp (unifSpec + (Salt × M →ₒ Range))) psf hr M Salt))
    (domainSample : PK → ProbComp Domain) (qSign qHash : ℕ)
    (hQ : signHashQueryBound
      (S' := Salt × Domain) (α := M × (Salt × Domain))
      (oa := adv.main pk) (qSign := qSign) (qHash := qHash))
    (hreg : (do let s ← domainSample pk; pure (psf.eval pk s, s) : ProbComp (Range × Domain)) =ᵈ
      (do let c ← ($ᵗ Range); let s ← psf.trapdoorSample pk sk c; pure (c, s)
            : ProbComp (Range × Domain))) :
    Pr{let x ← realGameVerifyFresh psf hr M Salt adv pk sk}[x = true]
      ≤ Pr{let x ← progGameVerifyFresh psf hr M Salt adv domainSample pk}[x = true]
        + collisionBound Salt qSign qHash := by
  let : MeasurableSpace (((M × (Salt × Domain)) × Bool) ×
    (((Salt × M →ₒ Range).QueryCache × Finset M) × Bool)) := ⊤
  have hcb : collisionBound Salt qSign qHash ≠ ⊤ := ENNReal.div_ne_top (by simp) (by simp)
  have hrun := gpv_measureTVDist_orig_verify_fresh_le_collisionBound psf hr M Salt pk sk adv
    domainSample (fun out => (fun v => (out, v)) <$> gpvVerifyRead psf M Salt pk out)
    qSign qHash hQ (gpvVerifyKont_no_sign psf M Salt pk) hreg
  rw [measureTVDist_eq_toReal_measureETVDist,
    ENNReal.toReal_le_toReal (measureETVDist_ne_top _ _) hcb] at hrun
  -- Both games are the same map of the two vehicle runs, whose distance `hrun` bounds.
  exact (prEvent_le_prEvent_add_measureETVDist _ _ _ .of_discrete).trans <|
    add_le_add_right ((measureETVDist_map_le _ _ _ .of_discrete).trans hrun) _

omit [DecidableEq Range] [SampleableType Range] [DecidableEq M] [DecidableEq Salt]
  [SampleableType Salt] [Fintype Salt] in
/-- **Lifted public-randomness run under the bundled state base.** Simulating a lifted
public-randomness `ProbComp` `oa` under the bundled identity base
`(QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp)` runs `oa` verbatim, pairing
each output with the unchanged state `s`. The hidden state is inert for public-randomness queries.
This is the bundled-base analogue of `unifFwdImpl.simulateQ_run` for a general state type `σ`. -/
theorem simulateQ_ofLift_liftTarget_run {σ : Type} {α : Type} (oa : ProbComp α) (s : σ) :
    (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp))
      (oa : OracleComp unifSpec α)).run s = (fun x => (x, s)) <$> oa := by
  simp

/-- **Keygen-averaging peel for the bundled `withStateOracle` semantics (reconstruction piece of the
game identification).** A surface computation that begins by lifting a public-randomness
`ProbComp` prefix `oa` (e.g. the GPV key generation `liftM hr.gen`) into the oracle world and then
continues with `rest` runs, under the bundled `withStateOracle hashImpl ∅` semantics from the
empty cache, as `oa` followed by the run of the continuation.

The public-randomness prefix touches neither the random-oracle cache nor the hidden state: it is
simulated by the lifted identity implementation (`QueryImpl.simulateQ_add_liftM_left` drops the
`hashImpl` summand on the lifted sub-computation, `simulateQ_ofLift_liftTarget_run` runs it as
`(·, ∅) <$> oa`), so its draws commute straight out of the bundle. This is the GPV-runtime keygen
peel of the game identification. -/
theorem withStateOracle_run'_liftM_bind {ι : Type} {hashSpec : OracleSpec ι}
    (hashImpl : QueryImpl hashSpec (StateT hashSpec.QueryCache ProbComp))
    {α β : Type} (oa : ProbComp α)
    (rest : α → OracleComp (unifSpec + hashSpec) β) :
    ((SemanticsVia.withStateOracle hashImpl ∅).interpret (liftM oa >>= rest)).run' ∅
      = oa >>= fun x => ((SemanticsVia.withStateOracle hashImpl ∅).interpret (rest x)).run' ∅ := by
  simp only [SemanticsVia.withStateOracle, simulateQ_bind, StateT.run'_eq, StateT.run_bind]
  rw [QueryImpl.simulateQ_add_liftM_left, simulateQ_ofLift_liftTarget_run, bind_map_left, map_bind]

/-- **Step 1 (sign-then-hash ≡ real) TV bound, over the pinned GPV game runs.**

This is the salt-inclusive sign-then-hash hop *over the pinned GPV game runs*, with the run-level
coupling supplied by the original-run cardinality telescope
`gpv_orig_flag_le_collisionBound`.
The real run `realGameRun … adv pk sk` (the real EUF-CMA game) and the programmed run
`progGameRun … adv domainSample pk` (the randomized sign-then-hash game of the collision reduction)
are the two distributions of the sign-then-hash hop; given the query bound `hQ` and PSF regularity
`hreg`, their total-variation distance is bounded by
`(collisionBound Salt qSign qHash).toReal` on any σ-algebra of the forgeries.

It is the GPV instance of the sign-then-hash surface
`measureTVDist_runtime_real_programmed_le_collisionBound_saltInclusive`, but unconditional and over
the actual game run.

**Proof route (original-run, inline salt).** The proof chains the identical-until-bad
reduction `gpv_measureTVDist_orig_run_le_prEvent_flag` — which bounds the Step-1 TV directly by the
run-level collision-flag probability of the flag-instrumented *original* (inline-salt) real handler
`gpvRealImplFlag` (consuming the universal off-bad agreement `gpvImplFlag_h_agree_good` and the
bad-monotonicity `h_mono`s) — with the original-run cardinality telescope
`gpv_orig_flag_le_collisionBound`, which bounds that flag probability by
`(collisionBound …).toReal`.  Because each signing salt is drawn inline at its step, this route
avoids the upfront-tape re-interleaving that a coupling over the front-loaded salt tape
(`TapeFactorization.lean`) would require; that tape-route coupling is not established here. -/
theorem gpv_measureTVDist_real_programmed_le_collisionBound
    [Nonempty Salt] [MeasurableSpace (M × (Salt × Domain))]
    (pk : PK) (sk : SK)
    (adv : SignatureAlg.UnforgeableAdversary
      (GPVHashAndSign (m := OracleComp (unifSpec + (Salt × M →ₒ Range))) psf hr M Salt))
    (domainSample : PK → ProbComp Domain) (qSign qHash : ℕ)
    (hQ : signHashQueryBound
      (S' := Salt × Domain) (α := M × (Salt × Domain))
      (oa := adv.main pk) (qSign := qSign) (qHash := qHash))
    (hreg : (do let s ← domainSample pk; pure (psf.eval pk s, s) : ProbComp (Range × Domain)) =ᵈ
      (do let c ← ($ᵗ Range); let s ← psf.trapdoorSample pk sk c; pure (c, s)
            : ProbComp (Range × Domain))) :
    measureTVDist (realGameRun psf hr M Salt adv pk sk)
        (progGameRun psf hr M Salt adv domainSample pk)
      ≤ (collisionBound Salt qSign qHash).toReal :=
  (gpv_measureTVDist_orig_run_le_prEvent_flag psf hr M Salt pk sk adv domainSample hreg).trans
    (gpv_orig_flag_le_collisionBound psf hr M Salt pk sk adv qSign qHash hQ)

/-! ## State-threading bridge: runtime ↦ bare random oracle

The GPV `runtime` interprets the surface program over the *sum* spec
`unifSpec + (Salt × M →ₒ Range)` via
`simulateQ' ((QueryImpl.ofLift unifSpec ProbComp).liftTarget _ + randomOracle)`. The reusable
state-threading bridge in `ProgramLogic/Relational/ProgrammingOracle.lean`
(`measureETVDist_simulateQ_randomOracle_withProgramming_le_prEvent_bad`) is instead stated for the
bare
single-spec lazy random oracle `simulateQ randomOracle`. The lemma
`runtimeRun_liftComp` is the missing reduction connecting the two: on a sub-computation that
only touches the random oracle (a hash-only `OracleComp (Salt × M →ₒ Range)` lifted into the sum),
the runtime's `ProbComp` run collapses to the bare `randomOracle` run from the empty cache. -/

omit [DecidableEq Range] [SampleableType Salt] [Fintype Salt] in
/-- **Pre-bridge.** On a random-oracle-only sub-computation `ob` lifted into the sum spec, the GPV
runtime's `ProbComp` run equals the bare lazy random-oracle run from the empty cache.

This is the reduction from the runtime's sum-spec `simulateQ'` interpreter down to the bare
`simulateQ randomOracle` form expected by the random-oracle state-threading bridge. It is
proved by unfolding `withStateOracle` and applying `QueryImpl.simulateQ_add_liftComp_right`, which
discards the (lifted-identity) uniform-sampling handler on a computation that never queries it. -/
theorem runtimeRun_liftComp {α : Type} (ob : OracleComp (Salt × M →ₒ Range) α) :
    runtimeRun M Salt (OracleComp.liftComp ob (unifSpec + (Salt × M →ₒ Range)))
      = StateT.run'
          (simulateQ (randomOracle :
            QueryImpl (Salt × M →ₒ Range) (StateT ((Salt × M →ₒ Range).QueryCache) ProbComp)) ob)
          ∅ := by
  rw [runtimeRun_eq_run'_simulateQ, QueryImpl.simulateQ_add_liftComp_right]

/-! ## Sign-then-hash ≡ real, up to the programming bad event

The "sign-then-hash ≡ real" hop replaces the real lazy random oracle by a `policy`-programmed one
(the simulator programs each fresh signing target with `psf.eval pk s` for a freshly sampled short
preimage `s`). This is **not** an exact distributional equality: it is exact up to the
*programming bad event*, namely that a freshly sampled signing salt collides with an entry already
present in the random-oracle cache. `measureTVDist_runtime_real_programmed_le_bad` is the exact
core of the hop: the total-variation distance between the real-runtime output and the
programmed-run output is bounded by the probability that the programming bad flag fires. -/

omit [DecidableEq Range] [SampleableType Salt] [Fintype Salt] in
/-- **Sign-then-hash up-to-bad TV bound.**

For any random-oracle-only sub-computation `ob` and any programming `policy`, the total-variation
distance between the *real* GPV runtime output and the *programmed* (sign-then-hash) output is
bounded by the probability that the programming bad flag fires during the programmed run.

This is the exact, statistical-distance form of the sign-then-hash hop: it is one TV bound, **not**
an exact equality (stating it as equality would be false, since a fresh salt can collide with a
cached entry). It combines the pre-bridge `runtimeRun_liftComp` with
`measureETVDist_simulateQ_randomOracle_withProgramming_le_prEvent_bad`. The downstream task is to
bound the right-hand bad-event probability by `collisionBound Salt qSign qHash` using regularity
`hreg` (to align the programmed value `psf.eval pk s` with the real uniform answer) and the
salt-collision union bound `prEvent_salt_collision_le_collisionBound`. -/
theorem measureTVDist_runtime_real_programmed_le_bad {α : Type} [MeasurableSpace α]
    (policy : OracleSpec.ProgrammingPolicy (Salt × M →ₒ Range))
    (ob : OracleComp (Salt × M →ₒ Range) α) :
    measureTVDist
        (runtimeRun M Salt (OracleComp.liftComp ob (unifSpec + (Salt × M →ₒ Range))))
        (StateT.run'
          (simulateQ (QueryImpl.withProgramming uniformSampleImpl policy) ob) (∅, false))
      ≤ (Pr{let z ← (simulateQ (QueryImpl.withProgramming uniformSampleImpl policy) ob).run
                (∅, false)}[z.2.2 = true]).toReal := by
  rw [runtimeRun_liftComp, measureTVDist_eq_toReal_measureETVDist]
  exact ENNReal.toReal_mono (prEvent_ne_top _)
    (measureETVDist_simulateQ_randomOracle_withProgramming_le_prEvent_bad policy ob ∅)

/-! ## Sign-then-hash hop bound (re-stated, salt-inclusive cache-hit bad event)

The up-to-bad core `measureTVDist_runtime_real_programmed_le_bad` above bounds the sign-then-hash TV
distance by the `withProgramming` *fire-on-miss* bad event over the random-oracle-only computation
`ob`. As the *salt-collision coupling and the hash-only granularity* section records, that bad event
is the wrong shape for GPV: the fire-on-miss flag is set the **first** time the policy fires on an
uncached point, so for the GPV
simulator (which programs at every fresh signing point) it fires *deterministically* — its
probability is near `1`, not `collisionBound`. Closing the core against `collisionBound` by way of
the fire-on-miss flag would therefore need the inequality "fire-on-miss ≤ salt-collision", which is
*false* for the GPV policy: the genuine salt-collision probability is `≈ collisionBound ≪ 1` while
the fire-on-miss probability is `≈ 1`. Moreover
the fresh signing salts — drawn in `unifSpec`, one step *before* each random-oracle query — are
invisible at `ob`'s granularity, so the `card / |Salt|` averaging is structurally absent from the
fire-on-miss flag.

`measureTVDist_runtime_real_programmed_le_collisionBound_saltInclusive` re-states the
sign-then-hash hop bound so its bad event is the genuine GPV salt-collision: a fresh signing salt
drawn in `unifSpec` landing in the recorded random-oracle cache restricted to its message slice (a
cache *hit* at a programmed point), modelled by the salt-averaged process `saltSeq c qSign` of the
telescope section. The per-step caches `c j` are the recorded random-oracle inputs seen by the
`j`-th signing query; the standard GPV cache-growth bound `card (c j) ≤ j + qHash` (the `j` prior
signing salts plus the up to `qHash` adversary hash queries) is supplied as `hcache`.

Crucially, the lemma does **not** route through the fire-on-miss bad event; it takes the
genuine *up-to-bad* coupling directly as `hcouple`: the total-variation distance between the real
and programmed runs is bounded by the salt-collision probability `Pr[saltSeq c qSign = true]`. This
is the correct identical-until-bad statement for the GPV game with bad event = cache-HIT salt
collision (the two runs differ only when a fresh salt collides with a recorded entry). It is
**true** (it is the real GPV up-to-bad bound, the cache-hit counterpart of the fire-on-miss
core `measureTVDist_runtime_real_programmed_le_bad`) and **non-vacuous** (`saltSeq c qSign` is a
genuine probabilistic process whose collision probability `prEvent_saltSeq_le_collisionBound`
bounds it strictly by `collisionBound < ⊤`, so `hcouple` is a real inequality between two `< ⊤`
quantities, not a `≤ ⊤` triviality; and the TV distance it bounds is in general positive, so it is
not vacuously `0 ≤ _`). Unlike the fire-on-miss route, `hcouple` is *satisfiable* by the GPV policy
precisely because its bad event is the small cache-hit collision rather than the deterministic
fire-on-miss.

`hcouple` names the joint-distribution coupling over the interleaved
salt-draw / random-oracle-query streams of the salt-inclusive signing run: each of the `qSign`
fresh salts is checked against the recorded cache slice of size `≤ j + qHash`, which is precisely
the `saltSeq` process. Once `hcouple` is discharged by the coupling, this lemma yields the loss-free
`measureTVDist ≤ (collisionBound Salt qSign qHash).toReal`. It is a surface statement off the
headline path: the headline bounds use `gpv_measureTVDist_real_programmed_le_collisionBound`,
proved by the inline-salt flag route.

The proof is loss-free: chain `hcouple` (TV distance ≤ `saltSeq` collision) with the
salt-averaged telescope `prEvent_saltSeq_le_collisionBound` (`saltSeq` collision ≤
`collisionBound`), then move to `ℝ` with `ENNReal.toReal_mono`. -/
omit [DecidableEq Range] in
theorem measureTVDist_runtime_real_programmed_le_collisionBound_saltInclusive
    [Nonempty Salt] {α : Type} [MeasurableSpace α] (qSign qHash : ℕ)
    (policy : OracleSpec.ProgrammingPolicy (Salt × M →ₒ Range))
    (ob : OracleComp (Salt × M →ₒ Range) α)
    (c : ℕ → Finset Salt) (hcache : ∀ j, (c j).card ≤ j + qHash)
    (hcouple : measureTVDist
        (runtimeRun M Salt (OracleComp.liftComp ob (unifSpec + (Salt × M →ₒ Range))))
        (StateT.run'
          (simulateQ (QueryImpl.withProgramming uniformSampleImpl policy) ob) (∅, false))
        ≤ (Pr{let x ← saltSeq (Salt := Salt) c qSign}[x = true]).toReal) :
    measureTVDist
        (runtimeRun M Salt (OracleComp.liftComp ob (unifSpec + (Salt × M →ₒ Range))))
        (StateT.run'
          (simulateQ (QueryImpl.withProgramming uniformSampleImpl policy) ob) (∅, false))
      ≤ (collisionBound Salt qSign qHash).toReal :=
  hcouple.trans <| ENNReal.toReal_mono (ENNReal.div_ne_top (by simp) (by simp))
    (prEvent_saltSeq_le_collisionBound Salt qSign qHash c hcache)

/-! ## Step 1 and the wiring to the headline bounds

**Step 1 (sign-then-hash ≡ real).** `gpv_measureTVDist_real_programmed_le_collisionBound` is proved
by the *original-run* route, with every signing salt drawn inline at its step: the
identical-until-bad reduction `gpv_measureTVDist_orig_run_le_prEvent_flag` bounds the salt-inclusive
sign-then-hash hop `measureTVDist realRun progRun` by the run-level collision-flag probability of
the flag-instrumented real handler `gpvRealImplFlag`, and the original-run cardinality telescope
`gpv_orig_flag_le_collisionBound` bounds that flag probability by `collisionBound`. The
front-tape factorization of `TapeFactorization.lean` (both game runs as `drawList ($ᵗ Salt) qSign`
followed by a tape-consuming run) is not on this path: it is reusable infrastructure whose own
coupling headline over the tape is not established.

**Wiring Step 1 to the headline bounds.** Two facts connect
`gpv_measureTVDist_real_programmed_le_collisionBound` to the headline bounds:

1. *Game identification.* The headline LHS `SignatureAlg.unforgeableAdvantage (runtime) adv` is
   `Pr{let x ← unforgeableExperiment (runtime) adv}[x = true]`, whose body runs `simulateQ impl
   (adv.main pk)` with each fresh signing salt drawn inline at an adversary-chosen point.
   `prEvent_unforgeableExp_eq_keygen_average` rewrites it as the keygen average of the per-key
   WriterT signing-log experiment, which `signedSet_eq_wasQueried` identifies with the per-key
   signed-set game `realGameVerifyFresh` (`advantage_eq_keygen_average_realGameVerifyFresh`), and
   `gpv_advantage_le_progGameVerifyFreshAvg_add_collisionBound` transfers the run-level bound of
   `gpv_measureTVDist_real_programmed_le_collisionBound` through the verification post-processing,
   so no front-loading of the adaptive salt draws is needed.
2. *Step 2 (collision extraction).* In the programmed sign-then-hash game every random-oracle entry
   carries the simulator's hidden short preimage; a fresh forgery on a programmed point with a
   *distinct* preimage is a collision under `psf.eval`, bounding `progAdv` by
   `collisionFindingAdvantage (reduction …)`. This is stated *pinned and true* over the concrete
   programmed forgery game and the concrete `reduction` body, with the exact-match branch handled by
   `programmedPreimageReduction`. -/

end GPVHashAndSign
