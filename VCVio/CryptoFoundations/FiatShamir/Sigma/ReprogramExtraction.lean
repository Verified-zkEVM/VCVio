/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/

module
public import VCVio.CryptoFoundations.FiatShamir.Sigma.KnowledgeExtraction
public import VCVio.CryptoFoundations.Rewinding.SubextractorOracle
import VCVio.CryptoFoundations.Rewinding.Finder
import VCVio.CryptoFoundations.Rewinding.ThresholdBounds

/-!
# Fiat–Shamir extraction by reprogramming one random-oracle entry

The prover, followed by the verifier's random-oracle query at its proof's index, is AFK's
algorithm `A` with one round (`FiatShamir.proverWithVerdict`): the index of a proof `(a, z)` is
`(msg, a)` and the verdict is the Σ-verifier's. `FiatShamir.reprogramTranscripts` is the one-round
case of `Rewinding.lazySubextractorTree`: the prover runs once against its frozen private tape and
a lazy random oracle; if the proof verifies, the answer at `(msg, a)` is reprogrammed to each
challenge other than the first, drawn without replacement, and the prover is rerun, every other
random-oracle answer and the private tape staying frozen (the reprogramming is
`Rewinding.TapeOracle.reprogram`, outside the reset policy). It stops when it has `k` accepting
transcripts with commitment `a`, or the challenges are exhausted, and returns the transcripts
(`FiatShamir.reprogramTranscripts_sound`). A `k`-ary extractor on lists of transcripts
(`SigmaProtocol.TranscriptsSpeciallySoundAt`) turns them into a witness
(`FiatShamir.reprogramExtractor`).

For `1 ≤ k`, a prover making at most `Q` random-oracle queries and `N` challenges, the acceptance
probability of the actual verifier (`FiatShamir.knowledgeAcceptance_eq`) is at most
`(Q + 1)(k − 1)/N + (1 − (k − 1)/N)·Pr[k transcripts found]`
(`FiatShamir.reprogramTranscripts_success`), and the expected number of prover runs is at most
`k + Q(k − 1)` (`FiatShamir.reprogramTranscripts_expectedCalls_le`), as in AFK, Lemma 4 and
Theorem 1. The success bound says nothing when `(Q + 1)(k − 1) ≥ N`. For a specially sound
Σ-protocol, the two-transcript extractor `SigmaProtocol.pairExtract` gives knowledge error
`(Q + 1)/N` (`FiatShamir.reprogramExtractor_success_two`), affine in the acceptance probability,
unlike the forking-lemma bound of `FiatShamir.knowledgeExtractor_success`.

These statements are for a fixed statement and message and the static transform, which hashes
`(msg, a)` without the statement. They bound success probability and the expected number of
prover runs, not running time: the reruns draw their challenges from `Rewinding.challengePool`,
which enumerates the challenge set, so the extractor runs only for small challenge sets, while the
bounds say something only for large `N`.

## References

* T. Attema, S. Fehr, M. Klooß, *Fiat-Shamir Transformation of Multi-Round Interactive Proofs*,
  TCC 2022, ePrint 2021/1377, Section 4.
-/

public section

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace FiatShamir

variable {Stmt Wit Commit PrvState Chal Resp : Type} {rel : Stmt → Wit → Bool}
variable (σ : SigmaProtocol ProbComp Stmt Wit Commit PrvState Chal Resp rel)
  (hr : GenerableRelation Stmt Wit rel) (M : Type)

/-- The prover followed by the verifier's random-oracle query at its proof's index, as AFK's
algorithm `A` with one round: the index of a proof `(a, z)` is `(msg, a)` and the verdict is the
Σ-verifier's on `(a, c, z)`. It returns the proof, the challenge and the verdict. -/
@[expose] def proverWithVerdict (prover : KnowledgeProver Stmt Commit Chal Resp M)
    (pk : Stmt) (msg : M) :
    OracleComp (unifSpec + (M × Commit →ₒ Chal)) ((Commit × Resp) × (Fin 1 → Chal) × Bool) :=
  Rewinding.proverWithVerdict (prover pk msg) (fun p _ => (msg, p.1))
    (fun p cs => σ.verify pk p.1 (cs 0) p.2)

/-- The commitment of the root run of a one-round tree of runs, and the transcript of each of its
children: the challenge and the response. -/
@[expose] def transcriptsOf
    (t : Rewinding.TableTree ((Commit × Resp) × (Fin 1 → Chal) × Bool)) :
    Commit × List (Chal × Resp) :=
  (t.root.1.1, t.children.map fun w => (w.root.2.1 0, w.root.1.2))

section

variable [DecidableEq M] [DecidableEq Commit] [SampleableType Chal] [DecidableEq Chal]

/-- Search for `k` accepting transcripts with a common commitment and pairwise distinct
challenges by reprogramming the random-oracle answer at the first proof's index: the one-round
case of `Rewinding.lazySubextractorTree`. It returns the commitment and the transcripts, the
first run's included, and the number of prover runs. -/
@[expose] def reprogramTranscripts (k : ℕ) (prover : KnowledgeProver Stmt Commit Chal Resp M)
    (pk : Stmt) (msg : M) : ProbComp (Option (Commit × List (Chal × Resp)) × ℕ) :=
  (fun z => (z.1.map transcriptsOf, z.2)) <$>
    Rewinding.lazySubextractorTree (prover pk msg) (fun p _ => (msg, p.1))
      (fun p cs => σ.verify pk p.1 (cs 0) p.2) 1 (fun _ => 0) (fun _ => k)

/-- Apply a `k`-ary extractor to the transcripts found by `FiatShamir.reprogramTranscripts`. -/
@[expose] def reprogramExtractor (k : ℕ)
    (ext : Stmt → Commit → List (Chal × Resp) → ProbComp Wit)
    (prover : KnowledgeProver Stmt Commit Chal Resp M) (pk : Stmt) (msg : M) :
    ProbComp (Option Wit × ℕ) := do
  let z ← reprogramTranscripts σ M k prover pk msg
  match z.1 with
  | none => pure (none, z.2)
  | some (a, T) => do
      let w ← ext pk a T
      pure (some w, z.2)

end

/-! ### The actual verifier as an honest run -/

section

variable [DecidableEq M] [DecidableEq Commit]

/-- The actual verifier's run after the prover, in the replay-oracle semantics, is the verdict of
`FiatShamir.proverWithVerdict` there. -/
theorem knowledgeVerifyRun_eq (prover : KnowledgeProver Stmt Commit Chal Resp M) (pk : Stmt)
    (msg : M) :
    knowledgeVerifyRun σ hr M prover pk msg =
      (fun z => z.2.2) <$> (simulateQ (Fork.unifForward M Commit Chal + Fork.roImpl M Commit Chal)
        (proverWithVerdict σ M prover pk msg)).run' (∅, []) := by
  unfold knowledgeVerifyRun proverWithVerdict Rewinding.proverWithVerdict
  simp only [FiatShamir, simulateQ_bind, simulateQ_pure, StateT.run'_eq, StateT.run_bind,
    map_bind, StateT.run_pure, map_pure]
  simp [HasQuery.query, QueryImpl.simulateQ_add_liftM_query_right, Fin.mOfFn]

section

variable [SampleableType Chal]

/-- The replay oracle of `Fork.roImpl`, with its fresh challenges drawn uniformly, is the lazy
random oracle, and its forwarded uniform queries are fresh private coins. -/
theorem simulateQ_forkImpl_eq_randomOracle {α : Type}
    (oa : OracleComp (unifSpec + (M × Commit →ₒ Chal)) α) :
    ∀ (cache : (M × Commit →ₒ Chal).QueryCache) (log : List (M × Commit)),
      simulateQ (QueryImpl.ofLift unifSpec ProbComp + uniformSampleImpl (spec := (Unit →ₒ Chal)))
        ((simulateQ (Fork.unifForward M Commit Chal + Fork.roImpl M Commit Chal) oa).run'
          (cache, log)) =
      (simulateQ (QueryImpl.parallelStateT (Rewinding.coins (S := Unit))
        (M × Commit →ₒ Chal).randomOracle) oa).run' ((), cache) := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro cache log; simp
  | query_bind t k ih =>
      intro cache log
      rcases t with n | mc
      · simp only [simulateQ_bind, simulateQ_spec_query, StateT.run'_eq, StateT.run_bind,
          QueryImpl.add_apply_inl, Fork.unifForward_apply, QueryImpl.parallelStateT_apply,
          StateT.run_lift, StateT.run_mk, Rewinding.coins, QueryImpl.liftTarget_apply_run,
          QueryImpl.ofLift_apply, bind_assoc, pure_bind, map_bind, bind_map_left, simulateQ_map,
          Fork.wrappedUniformQuery]
        refine bind_congr fun u => ?_
        have h := ih u cache log
        simp only [StateT.run'_eq, simulateQ_map, Rewinding.coins] at h
        simpa [Prod.map] using h
      · cases hc : cache mc with
        | some v =>
            simp only [simulateQ_bind, simulateQ_spec_query, StateT.run'_eq, StateT.run_bind,
              QueryImpl.add_apply_inr, QueryImpl.parallelStateT_apply, StateT.run_mk,
              Fork.roImpl_run_some M mc cache log v hc, randomOracle.run_eq, hc, pure_bind,
              map_pure, Prod.map]
            simpa [StateT.run'_eq] using ih v cache log
        | none =>
            simp only [simulateQ_bind, simulateQ_spec_query, StateT.run'_eq, StateT.run_bind,
              QueryImpl.add_apply_inr, QueryImpl.parallelStateT_apply, StateT.run_mk,
              Fork.roImpl_run_none M mc cache log hc, randomOracle.run_eq, hc, bind_assoc,
              pure_bind, map_bind, Fork.wrappedChallengeQuery, simulateQ_map,
                uniformSampleImpl_apply]
            refine bind_congr fun v => ?_
            simp only [map_pure, pure_bind, Prod.map, id]
            simpa [StateT.run'_eq] using ih v (cache.cacheQuery mc v) (log ++ [mc])

/-- The acceptance probability of the actual verifier is the probability that one honest run of
`FiatShamir.proverWithVerdict`, with fresh private coins and a lazy random oracle, verifies. -/
theorem knowledgeAcceptance_eq (prover : KnowledgeProver Stmt Commit Chal Resp M) (pk : Stmt)
    (msg : M) :
    knowledgeAcceptance σ hr M prover pk msg =
      Pr{let z ← (simulateQ (QueryImpl.parallelStateT (Rewinding.coins (S := Unit))
        (M × Commit →ₒ Chal).randomOracle) (proverWithVerdict σ M prover pk msg)).run'
          ((), ∅)}[z.2.2 = true] := by
  let : UniformAnswerMeasure (Unit →ₒ Chal) := UniformAnswerMeasure.ofFiniteNonempty _
  have hU := Fork.simulateQ_uniformImpl_evalDistEq
    ((simulateQ (Fork.unifForward M Commit Chal + Fork.roImpl M Commit Chal)
      (proverWithVerdict σ M prover pk msg)).run' (∅, []))
  rw [simulateQ_forkImpl_eq_randomOracle] at hU
  unfold knowledgeAcceptance
  rw [knowledgeVerifyRun_eq, prEvent_map, ← hU.prEvent_eq]

end

end

/-! ### Soundness, success and cost -/

private theorem isQueryBoundP_of_nmaHashQueryBound {α : Type}
    {oa : OracleComp (unifSpec + (M × Commit →ₒ Chal)) α} {Q : ℕ}
    (h : nmaHashQueryBound (M := M) (oa := oa) Q) :
    OracleComp.IsQueryBoundP oa (· matches .inr _) Q := by
  unfold nmaHashQueryBound at h
  exact h

section

variable [DecidableEq M] [DecidableEq Commit] [SampleableType Chal] [DecidableEq Chal]

/-- Every output of `FiatShamir.reprogramTranscripts` consists of `k` accepting transcripts with
the returned commitment and pairwise distinct challenges. -/
theorem reprogramTranscripts_sound {k : ℕ} (hk : 1 ≤ k)
    (prover : KnowledgeProver Stmt Commit Chal Resp M) (pk : Stmt) (msg : M)
    (z : Option (Commit × List (Chal × Resp)) × ℕ)
    (hz : z ∈ support (reprogramTranscripts σ M k prover pk msg))
    (a : Commit) (T : List (Chal × Resp)) (hT : z.1 = some (a, T)) :
    (∀ p ∈ T, σ.verify pk a p.1 p.2 = true) ∧ (T.map Prod.fst).Nodup ∧ T.length = k := by
  classical
  let index : Commit × Resp → Fin 1 → M × Commit := fun p _ => (msg, p.1)
  let verdict : Commit × Resp → (Fin 1 → Chal) → Bool := fun p cs => σ.verify pk p.1 (cs 0) p.2
  obtain ⟨B, KR, hB, hq⟩ :=
    Rewinding.TapeOracle.exists_box_keys (Rewinding.proverWithVerdict (prover pk msg) index verdict)
  let d : KR := ⟨_, Rewinding.mem_runOnTables (prover pk msg) index verdict B KR hq
    (fun _ => 0) (fun _ => Classical.arbitrary Chal) 0⟩
  rw [reprogramTranscripts, support_map] at hz
  obtain ⟨z', hz', rfl⟩ := hz
  obtain ⟨t, ht, htr⟩ := Option.map_eq_some_iff.1 hT
  obtain ⟨Tp, t', rfl, hacc⟩ := Rewinding.lazySubextractorTree_sound (prover pk msg) index verdict
    B KR hB hq d (fun _ : Fin 1 => (0 : Fin 1)) (fun _ => k) (fun _ => hk) z' hz' t ht
  rw [Rewinding.TableTree.Accepting] at hacc
  obtain ⟨j, ws, rfl, hlen, hnd, hws⟩ := hacc
  have hroot : ∀ {X : Type} (t : X) (vs : List (Rewinding.TableTree X)),
      (Rewinding.TableTree.node t vs).root = t := fun _ _ => rfl
  set run := Rewinding.runOnTables (prover pk msg) index verdict B KR Tp with hrun
  set idx := Rewinding.indexOnTables (prover pk msg) index verdict B KR d
    (fun _ : Fin 1 => (0 : Fin 1)) Tp 0 with hidxdef
  -- the transcripts are those of the children's runs
  simp only [transcriptsOf, Rewinding.TableTree.map_node, Rewinding.TableTree.children,
    List.map_map, Function.comp_def, Rewinding.TableTree.root_map, Prod.mk.injEq] at htr
  rw [hroot] at htr
  obtain ⟨rfl, rfl⟩ := htr
  -- the index of a run is `(msg, its commitment)`
  have hidx : ∀ g, (idx g : M × Commit) = (msg, (run g).1.1) := fun g =>
    Rewinding.val_indexOnTables (prover pk msg) index verdict B KR hq d _ Tp 0 g
  have hcommit : ∀ w ∈ ws, (run w.root).1.1 = (run j).1.1 := by
    intro w hw
    have h := congrArg Subtype.val (hws w hw).2.1
    rw [hidx, hidx] at h
    exact (Prod.mk.inj h).2
  have hchal : ∀ g, (run g).2.1 0 = g (idx g) := by
    intro g
    rw [Rewinding.runOnTables_answer (prover pk msg) index verdict B KR hq Tp g 0]
    congr 1
    exact Subtype.ext (hidx g).symm
  refine ⟨fun p hp => ?_, ?_, by simp [hlen]⟩
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hp
    obtain ⟨-, -, hleaf⟩ := hws w hw
    rw [Rewinding.TableTree.Accepting] at hleaf
    obtain ⟨j', hj', hv⟩ := hleaf
    subst hj'
    have hv' : (run j').2.2 = true := hv
    rw [Rewinding.runOnTables_verdict] at hv'
    rw [← hcommit _ hw]
    exact hv'
  · have hmap : (ws.map fun w => ((run w.root).2.1 0, (run w.root).1.2)).map Prod.fst =
        ws.map fun w => w.root (idx j) := by
      rw [List.map_map]
      refine List.map_congr_left fun w hw => ?_
      simp only [Function.comp_apply]
      rw [hchal, (hws w hw).2.1]
    rw [hmap]
    exact hnd

/-- **Success of the search** (AFK, Lemma 4). For `1 ≤ k` and a prover making at most `Q`
random-oracle queries, the acceptance probability of the actual verifier is at most
`(Q + 1)(k − 1)/N + (1 − (k − 1)/N)·Pr[k transcripts found]`. -/
theorem reprogramTranscripts_success [Fintype Chal] {k : ℕ} (hk : 1 ≤ k)
    (prover : KnowledgeProver Stmt Commit Chal Resp M) (pk : Stmt) (msg : M) (Q : ℕ)
    (hQ : nmaHashQueryBound (M := M) (oa := prover pk msg) Q) :
    knowledgeAcceptance σ hr M prover pk msg ≤
      (Q + 1 : ℝ≥0∞) * (((k - 1 : ℕ) : ℝ≥0∞) / Fintype.card Chal) +
        (1 - ((k - 1 : ℕ) : ℝ≥0∞) / Fintype.card Chal) *
          Pr{let z ← reprogramTranscripts σ M k prover pk msg}[z.1.isSome] := by
  have hQ' := isQueryBoundP_of_nmaHashQueryBound M hQ
  by_cases hkN : k ≤ Fintype.card Chal
  · have h := Rewinding.lazySubextractorTree_success (prover pk msg) (fun p _ => (msg, p.1))
      (fun p cs => σ.verify pk p.1 (cs 0) p.2) (fun _ : Fin 1 => (0 : Fin 1)) (fun _ => k)
      (fun _ => ⟨hk, hkN⟩) Q
      (by convert hQ' using 2; rename_i t; cases t <;> rfl)
    have hκ : Rewinding.thresholdError (fun _ : Fin 1 => Chal) (fun _ => k) =
        ((k - 1 : ℕ) : ℝ≥0∞) / Fintype.card Chal := by
      rw [Rewinding.thresholdError, Fin.prod_univ_one,
        ENNReal.sub_sub_cancel ENNReal.one_ne_top (Rewinding.thresholdError_ratio_le_one hk hkN)]
    rw [hκ] at h
    set L := Rewinding.lazySubextractorTree (prover pk msg) (fun p _ => (msg, p.1))
      (fun p cs => σ.verify pk p.1 (cs 0) p.2) 1 (fun _ : Fin 1 => (0 : Fin 1)) (fun _ => k) with hL
    have hPr : Pr{let z ← reprogramTranscripts σ M k prover pk msg}[z.1.isSome] =
        Pr{let z ← L}[z.1.isSome] := by
      rw [reprogramTranscripts, ← hL, prEvent_map]
      simp [Option.isSome_map]
    rw [knowledgeAcceptance_eq, hPr]
    exact h
  · have hN : (Fintype.card Chal : ℝ≥0∞) ≠ 0 := by simp [Fintype.card_ne_zero]
    have h1 : 1 ≤ ((k - 1 : ℕ) : ℝ≥0∞) / Fintype.card Chal := by
      rw [ENNReal.le_div_iff_mul_le (Or.inl hN) (Or.inl (ENNReal.natCast_ne_top _)), one_mul]
      exact_mod_cast (by omega : Fintype.card Chal ≤ k - 1)
    calc knowledgeAcceptance σ hr M prover pk msg ≤ 1 := by
          rw [knowledgeAcceptance_eq]
          exact prEvent_le_one _
      _ ≤ (Q + 1 : ℝ≥0∞) * (((k - 1 : ℕ) : ℝ≥0∞) / Fintype.card Chal) :=
          one_le_mul_of_one_le_of_one_le le_add_self h1
      _ ≤ _ := le_self_add

/-- **Cost of the search** (AFK, Lemma 4). For `1 ≤ k` and a prover making at most `Q`
random-oracle queries, the expected number of prover runs is at most `k + Q(k − 1)`. -/
theorem reprogramTranscripts_expectedCalls_le {k : ℕ} (hk : 1 ≤ k)
    (prover : KnowledgeProver Stmt Commit Chal Resp M) (pk : Stmt) (msg : M) (Q : ℕ)
    (hQ : nmaHashQueryBound (M := M) (oa := prover pk msg) Q) :
    Rewinding.expectedCalls (reprogramTranscripts σ M k prover pk msg) ≤
      ((k + Q * (k - 1) : ℕ) : ℝ≥0∞) := by
  have hQ' := isQueryBoundP_of_nmaHashQueryBound M hQ
  rw [reprogramTranscripts, Rewinding.expectedCalls_map_output]
  refine (Rewinding.lazySubextractorTree_expectedCalls_le (prover pk msg) (fun p _ => (msg, p.1))
    (fun p cs => σ.verify pk p.1 (cs 0) p.2) (fun _ : Fin 1 => (0 : Fin 1)) (fun _ => k)
    (fun _ => hk) Q (by convert hQ' using 2; rename_i t; cases t <;> rfl)).trans_eq ?_
  simp only [Finset.univ_unique, Finset.prod_singleton]
  push_cast
  ring

/-- **Success of the extractor** (AFK, Theorem 1, the success half) at a fixed statement and
message, for the static transform. For a `k`-ary extractor that is `k`-special sound at `pk`,
`1 ≤ k` and a prover making at most `Q` random-oracle queries, the acceptance probability of the
actual verifier is at most `(Q + 1)(k − 1)/N + (1 − (k − 1)/N)·Pr[a valid witness is extracted]`.
The bound says nothing when `(Q + 1)(k − 1) ≥ N`. -/
theorem reprogramExtractor_success [Fintype Chal] {k : ℕ} (hk : 1 ≤ k)
    (ext : Stmt → Commit → List (Chal × Resp) → ProbComp Wit)
    (prover : KnowledgeProver Stmt Commit Chal Resp M) (pk : Stmt) (msg : M) (Q : ℕ)
    (hss : σ.TranscriptsSpeciallySoundAt k ext pk)
    (hQ : nmaHashQueryBound (M := M) (oa := prover pk msg) Q) :
    knowledgeAcceptance σ hr M prover pk msg ≤
      (Q + 1 : ℝ≥0∞) * (((k - 1 : ℕ) : ℝ≥0∞) / Fintype.card Chal) +
        (1 - ((k - 1 : ℕ) : ℝ≥0∞) / Fintype.card Chal) *
          Pr{let z ← reprogramExtractor σ M k ext prover pk msg}[z.1.any (rel pk) = true] := by
  refine (reprogramTranscripts_success σ hr M hk prover pk msg Q hQ).trans ?_
  gcongr
  let : MeasurableSpace (Option (Commit × List (Chal × Resp)) × ℕ) := ⊤
  have h1 := prEvent_bind_eq_lintegral_of_discrete (reprogramTranscripts σ M k prover pk msg) pure
    (fun z => z.1.isSome = true)
  simp only [bind_pure] at h1
  rw [h1, reprogramExtractor, prEvent_bind_eq_lintegral_of_discrete]
  refine lintegral_mono_ae (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete
    fun z hz => ?_)
  rcases z with ⟨_ | ⟨a, T⟩, n⟩
  · simp
  · have hsound := reprogramTranscripts_sound σ M hk prover pk msg _ hz a T rfl
    have hall : ∀ w ∈ support (ext pk a T), rel pk w = true :=
      hss a T hsound.1 hsound.2.1 hsound.2.2
    have h2 : Pr{let y ← (ext pk a T >>= fun w => (pure (some w, n) : ProbComp _))}[
        y.1.any (rel pk) = true] = 1 := by
      rw [bind_pure_comp, prEvent_map,
        prEvent_congr_of_support _ _ (fun _ => True) fun w hw => by simp [hall w hw]]
      simp
    simp only [prEvent_pure, Option.isSome_some, ↓reduceIte]
    simp only [h2, le_refl]

/-- **Cost of the extractor.** For `1 ≤ k` and a prover making at most `Q` random-oracle queries,
the expected number of prover runs is at most `k + Q(k − 1)`. -/
theorem reprogramExtractor_expectedCalls_le {k : ℕ} (hk : 1 ≤ k)
    (ext : Stmt → Commit → List (Chal × Resp) → ProbComp Wit)
    (prover : KnowledgeProver Stmt Commit Chal Resp M) (pk : Stmt) (msg : M) (Q : ℕ)
    (hQ : nmaHashQueryBound (M := M) (oa := prover pk msg) Q) :
    Rewinding.expectedCalls (reprogramExtractor σ M k ext prover pk msg) ≤
      ((k + Q * (k - 1) : ℕ) : ℝ≥0∞) := by
  refine (Rewinding.expectedCalls_bind_le_add _ _ 0 fun z _ y hy => ?_).trans ?_
  · rcases z with ⟨_ | ⟨a, T⟩, n⟩
    · simp only [support_pure, Set.mem_singleton_iff] at hy
      subst hy
      exact le_rfl
    · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hy
      obtain ⟨w, -, rfl⟩ := hy
      exact le_rfl
  · simpa using reprogramTranscripts_expectedCalls_le σ M hk prover pk msg Q hQ

/-- **Two transcripts.** For a specially sound Σ-protocol, the extractor with
`SigmaProtocol.pairExtract` gives knowledge error `(Q + 1)/N`: the acceptance probability of the
actual verifier is at most `(Q + 1)/N + (1 − 1/N)·Pr[a valid witness is extracted]`. -/
theorem reprogramExtractor_success_two [Fintype Chal] (fb : ProbComp Wit)
    (hss : σ.SpeciallySound) (prover : KnowledgeProver Stmt Commit Chal Resp M) (pk : Stmt)
    (msg : M) (Q : ℕ) (hQ : nmaHashQueryBound (M := M) (oa := prover pk msg) Q) :
    knowledgeAcceptance σ hr M prover pk msg ≤
      (Q + 1 : ℝ≥0∞) * (1 / Fintype.card Chal) +
        (1 - 1 / Fintype.card Chal) *
          Pr{let z ← reprogramExtractor σ M 2 (σ.pairExtract fb) prover pk msg}[
            z.1.any (rel pk) = true] := by
  simpa using reprogramExtractor_success σ hr M (k := 2) (by norm_num) (σ.pairExtract fb) prover
    pk msg Q (σ.transcriptsSpeciallySoundAt_two_of_speciallySoundAt fb (hss pk)) hQ

end

end FiatShamir
