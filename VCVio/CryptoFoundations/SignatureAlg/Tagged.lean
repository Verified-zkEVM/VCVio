/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.CryptoFoundations.SignatureAlg.Transcript
public import VCVio.OracleComp.QueryTracking.QueryBound.Tagged
import VCVio.OracleComp.QueryTracking.QueryBound.Weighted
import VCVio.OracleComp.QueryTracking.SubSpec

/-!
# The tagged unforgeability experiment

A budget on an unforgeability adversary, `IsQueryBoundP (adv.main pk) p n`, counts the queries
of the adversary's own program. The experiment around it also queries the ambient oracles, to
generate keys, answer signing queries and verify the forgery. The budget is therefore not a bound
on the queries of the experiment. Tagging separates the two: the *tagged experiment* runs the
scheme with every query tagged `k₀` and the adversary with every ambient query tagged `k₁`, over
`spec.tagged K`. The two tagged-experiment results below, together with
`OracleComp.IsQueryBoundP.cnt_le_of_mem_support_run_extendState`, give a pathwise count of the
adversary's queries on every run of the experiment under any stateful handler.

The budget bounds rest on `isQueryBoundP_runWithSigningOracle_simulateQ_addLift`. Run a program
through an interpretation `G` of its ambient oracles and a signing oracle, where each `p`-query of
the program, ambient or signing, costs at most one `q`-query and every other query costs none.
Then a `p`-budget of the program is a `q`-budget of the run.

## Main statements

* `SignatureAlg.simulateQ_untag_unforgeableExperiment_tagWith`: forgetting the tags of the tagged
  experiment gives the unforgeability experiment. Any statement about a run of the experiment
  under a handler `so` is therefore a statement about a run of the tagged experiment under
  `so ∘ₛ untag`.
* `SignatureAlg.isQueryBoundP_unforgeableExperiment_tagWith`: the adversary's budget `n` for `p`
  is a budget `n` of the whole tagged experiment for any predicate `q` that no `k₀`-tagged query
  satisfies and whose `k₁`-tagged queries are `p`-queries.
* `SignatureAlg.isQueryBoundP_runWithSigningOracle_simulateQ_addLift`: the budget bound for the
  run with the signing oracle described above.
* `SignatureAlg.isQueryBoundP_unforgeableExperiment_mapOracles_add`,
  `SignatureAlg.isQueryBoundP_unforgeableTranscriptExperiment_mapOracles_add`: when key generation
  makes no `q`-query and verification up to `V`, an adversary's budget `n` gives the budget
  `n + V` of the experiment and of its transcript.
* `SignatureAlg.isQueryBoundP_unforgeableExperiment_mapOracles`,
  `SignatureAlg.isQueryBoundP_unforgeableTranscriptExperiment_mapOracles`: when key generation,
  signing and verification make no `q`-query, the budget is a budget of the experiment and of its
  transcript. The tagged experiment is the case in which `G` tags.
* `SignatureAlg.isQueryBoundP_unforgeableTranscriptExperiment_mapOracles_sign`: when the budget
  counts signing queries, each signature makes at most one `q`-query and nothing else makes any,
  the number of signing queries bounds the `q`-queries of the transcript experiment.
* `SignatureAlg.allQueriesSatisfy_mapOracles`: the interpreted adversary makes only ambient
  queries of a predicate that every interpretation `G t` respects.
-/

public section

open OracleSpec OracleComp QueryImpl

namespace SignatureAlg

variable {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'} {M PK SK S : Type}

/-! ## Query budgets through the signing oracle -/

/-- Run a `p`-bounded-by-`n` program through an interpretation `G` of its ambient oracles and the
signing oracle of `sigAlg`. If `G` and signing each spend at most one `q`-query on a `p`-query
and none on any other query, the run is `q`-bounded by `n`. -/
theorem isQueryBoundP_runWithSigningOracle_simulateQ_addLift
    (sigAlg : SignatureAlg (OracleComp spec') M PK SK S) (pk : PK) (sk : SK)
    (G : QueryImpl spec (OracleComp spec')) {p : ι ⊕ M → Prop} [DecidablePred p]
    {q : ι' → Prop} [DecidablePred q] {α : Type} {oa : OracleComp (spec + (M →ₒ S)) α} {n : ℕ}
    (h : IsQueryBoundP oa p n)
    (hG_p : ∀ t, p (.inl t) → IsQueryBoundP (G t) q 1)
    (hG_np : ∀ t, ¬ p (.inl t) → IsQueryBoundP (G t) q 0)
    (hsign_p : ∀ msg, p (.inr msg) → IsQueryBoundP (sigAlg.sign pk sk msg) q 1)
    (hsign_np : ∀ msg, ¬ p (.inr msg) → IsQueryBoundP (sigAlg.sign pk sk msg) q 0) :
    IsQueryBoundP (sigAlg.runWithSigningOracle pk sk
      (simulateQ (G.addLift (QueryImpl.id' (M →ₒ S))) oa)) q n := by
  rw [runWithSigningOracle, ← QueryImpl.simulateQ_compose]
  have hinl : ∀ t, (((spec'.passthrough + sigAlg.signingOracle pk sk) ∘ₛ
      G.addLift (QueryImpl.id' (M →ₒ S))) (.inl t)).run = (·, ∅) <$> G t := fun t => by
    simp [QueryImpl.simulateQ_add_liftM_left, writerT_run_simulateQ_liftTarget]
  have hinr : ∀ msg k, IsQueryBoundP (sigAlg.sign pk sk msg) q k →
      IsQueryBoundP (((spec'.passthrough + sigAlg.signingOracle pk sk) ∘ₛ
        G.addLift (QueryImpl.id' (M →ₒ S))) (.inr msg)).run q k := fun msg k h => by
    simpa [QueryImpl.simulateQ_add_liftM_right, signingOracle] using h
  refine IsQueryBoundP.simulateQ_run_writerT_of_step h ?_ ?_
  · rintro (t | msg) hp
    · rw [hinl, isQueryBoundP_map_iff]
      exact hG_p t hp
    · exact hinr msg 1 (hsign_p msg hp)
  · rintro (t | msg) hp
    · rw [hinl, isQueryBoundP_map_iff]
      exact hG_np t hp
    · exact hinr msg 0 (hsign_np msg hp)

/-! ## Query budgets of the experiment -/

section MapOracles

variable {SK' : Type} {sigAlg' : SignatureAlg (OracleComp spec') M PK SK' S}
  (G : QueryImpl spec (OracleComp spec')) {p : ι ⊕ M → Prop} [DecidablePred p]
  {q : ι' → Prop} [DecidablePred q] {n : ℕ}

/-- Let `G` spend at most one `q`-query on each ambient `p`-query and none on any other ambient
query, let signing of `sigAlg'` spend at most one `q`-query on each `p`-signing query and none on
any other, let key generation make no `q`-query, and let verification make at most `V`. Then the
experiment of `sigAlg'` against an adversary with `p`-budget `n` whose ambient oracles are
interpreted through `G` makes at most `n + V` `q`-queries. -/
theorem isQueryBoundP_unforgeableExperiment_mapOracles_add
    {sigAlg : SignatureAlg (OracleComp spec) M PK SK S} {adv : UnforgeableAdversary sigAlg}
    {V : ℕ} (hadv : ∀ pk, IsQueryBoundP (adv.main pk) p n)
    (hG_p : ∀ t, p (.inl t) → IsQueryBoundP (G t) q 1)
    (hG_np : ∀ t, ¬ p (.inl t) → IsQueryBoundP (G t) q 0)
    (hkeygen : IsQueryBoundP sigAlg'.keygen q 0)
    (hsign_p : ∀ pk sk msg, p (.inr msg) → IsQueryBoundP (sigAlg'.sign pk sk msg) q 1)
    (hsign_np : ∀ pk sk msg, ¬ p (.inr msg) → IsQueryBoundP (sigAlg'.sign pk sk msg) q 0)
    (hverify : ∀ pk msg sig, IsQueryBoundP (sigAlg'.verify pk msg sig) q V) :
    IsQueryBoundP (unforgeableExperiment (adv.mapOracles G (sigAlg' := sigAlg'))) q (n + V) := by
  rw [unforgeableExperiment, show n + V = 0 + (n + (V + 0)) by omega]
  refine isQueryBoundP_bind hkeygen fun ⟨pk, sk⟩ _ => ?_
  refine isQueryBoundP_bind ?_ fun ⟨⟨msg, sig⟩, _⟩ _ =>
    isQueryBoundP_bind (hverify pk msg sig) fun _ _ => isQueryBoundP_pure _ _ _
  rw [UnforgeableAdversary.mapOracles_main]
  exact isQueryBoundP_runWithSigningOracle_simulateQ_addLift _ pk sk _ (hadv pk) hG_p hG_np
    (hsign_p pk sk) (hsign_np pk sk)

/-- Let `G` spend at most one `q`-query on each ambient `p`-query and none on any other ambient
query, and let key generation, signing and verification of `sigAlg'` make no `q`-query. Then
the experiment of `sigAlg'` against an adversary with `p`-budget `n` whose ambient oracles are
interpreted through `G` makes at most `n` `q`-queries. -/
theorem isQueryBoundP_unforgeableExperiment_mapOracles
    {sigAlg : SignatureAlg (OracleComp spec) M PK SK S} {adv : UnforgeableAdversary sigAlg}
    (hadv : ∀ pk, IsQueryBoundP (adv.main pk) p n)
    (hG_p : ∀ t, p (.inl t) → IsQueryBoundP (G t) q 1)
    (hG_np : ∀ t, ¬ p (.inl t) → IsQueryBoundP (G t) q 0)
    (hkeygen : IsQueryBoundP sigAlg'.keygen q 0)
    (hsign : ∀ pk sk msg, IsQueryBoundP (sigAlg'.sign pk sk msg) q 0)
    (hverify : ∀ pk msg sig, IsQueryBoundP (sigAlg'.verify pk msg sig) q 0) :
    IsQueryBoundP (unforgeableExperiment (adv.mapOracles G (sigAlg' := sigAlg'))) q n :=
  isQueryBoundP_unforgeableExperiment_mapOracles_add G hadv hG_p hG_np hkeygen
    (fun pk sk msg _ => (hsign pk sk msg).mono zero_le_one) (fun pk sk msg _ => hsign pk sk msg)
    hverify

/-- The bound of `isQueryBoundP_unforgeableExperiment_mapOracles_add` for the transcript
experiment. -/
theorem isQueryBoundP_unforgeableTranscriptExperiment_mapOracles_add
    {sigAlg : SignatureAlg (OracleComp spec) M PK SK S} {adv : UnforgeableAdversary sigAlg}
    {V : ℕ} (hadv : ∀ pk, IsQueryBoundP (adv.main pk) p n)
    (hG_p : ∀ t, p (.inl t) → IsQueryBoundP (G t) q 1)
    (hG_np : ∀ t, ¬ p (.inl t) → IsQueryBoundP (G t) q 0)
    (hkeygen : IsQueryBoundP sigAlg'.keygen q 0)
    (hsign_p : ∀ pk sk msg, p (.inr msg) → IsQueryBoundP (sigAlg'.sign pk sk msg) q 1)
    (hsign_np : ∀ pk sk msg, ¬ p (.inr msg) → IsQueryBoundP (sigAlg'.sign pk sk msg) q 0)
    (hverify : ∀ pk msg sig, IsQueryBoundP (sigAlg'.verify pk msg sig) q V) :
    IsQueryBoundP (unforgeableTranscriptExperiment (adv.mapOracles G (sigAlg' := sigAlg'))) q
      (n + V) :=
  (isQueryBoundP_iff_of_map_eq (map_wins_unforgeableTranscriptExperiment _)).2 <|
    isQueryBoundP_unforgeableExperiment_mapOracles_add G hadv hG_p hG_np hkeygen hsign_p hsign_np
      hverify

/-- The bound of `isQueryBoundP_unforgeableExperiment_mapOracles` for the transcript
experiment. -/
theorem isQueryBoundP_unforgeableTranscriptExperiment_mapOracles
    {sigAlg : SignatureAlg (OracleComp spec) M PK SK S} {adv : UnforgeableAdversary sigAlg}
    (hadv : ∀ pk, IsQueryBoundP (adv.main pk) p n)
    (hG_p : ∀ t, p (.inl t) → IsQueryBoundP (G t) q 1)
    (hG_np : ∀ t, ¬ p (.inl t) → IsQueryBoundP (G t) q 0)
    (hkeygen : IsQueryBoundP sigAlg'.keygen q 0)
    (hsign : ∀ pk sk msg, IsQueryBoundP (sigAlg'.sign pk sk msg) q 0)
    (hverify : ∀ pk msg sig, IsQueryBoundP (sigAlg'.verify pk msg sig) q 0) :
    IsQueryBoundP (unforgeableTranscriptExperiment (adv.mapOracles G (sigAlg' := sigAlg'))) q n :=
  isQueryBoundP_unforgeableTranscriptExperiment_mapOracles_add G hadv hG_p hG_np hkeygen
    (fun pk sk msg _ => (hsign pk sk msg).mono zero_le_one) (fun pk sk msg _ => hsign pk sk msg)
    hverify

/-- Let every signing query be a `p`-query, let `G` and key generation and verification of
`sigAlg'` make no `q`-query, and let signing make at most one. Then the transcript experiment of
`sigAlg'` against an adversary with `p`-budget `n` whose ambient oracles are interpreted through
`G` makes at most `n` `q`-queries. -/
theorem isQueryBoundP_unforgeableTranscriptExperiment_mapOracles_sign
    {sigAlg : SignatureAlg (OracleComp spec) M PK SK S} {adv : UnforgeableAdversary sigAlg}
    (hadv : ∀ pk, IsQueryBoundP (adv.main pk) p n)
    (hp : ∀ msg, p (.inr msg))
    (hG : ∀ t, IsQueryBoundP (G t) q 0)
    (hkeygen : IsQueryBoundP sigAlg'.keygen q 0)
    (hsign : ∀ pk sk msg, IsQueryBoundP (sigAlg'.sign pk sk msg) q 1)
    (hverify : ∀ pk msg sig, IsQueryBoundP (sigAlg'.verify pk msg sig) q 0) :
    IsQueryBoundP (unforgeableTranscriptExperiment (adv.mapOracles G (sigAlg' := sigAlg'))) q n :=
  isQueryBoundP_unforgeableTranscriptExperiment_mapOracles_add G hadv
    (fun t _ => (hG t).mono zero_le_one) (fun t _ => hG t) hkeygen
    (fun pk sk msg _ => hsign pk sk msg)
    (fun _ _ msg h => (h (hp msg)).elim) hverify

/-- An adversary whose ambient oracles are interpreted through `G` makes only `allowed` ambient
queries when every interpretation `G t` does: its signing queries are passed on unchanged. -/
theorem allQueriesSatisfy_mapOracles {sigAlg : SignatureAlg (OracleComp spec) M PK SK S}
    (adv : UnforgeableAdversary sigAlg) {allowed : ι' → Prop}
    (hG : ∀ t, AllQueriesSatisfy (G t) allowed) (pk : PK) :
    AllQueriesSatisfy ((adv.mapOracles G (sigAlg' := sigAlg')).main pk)
      (Sum.elim allowed fun _ ↦ True) := by
  classical
  rw [UnforgeableAdversary.mapOracles_main, ← isQueryBoundP_zero_iff]
  have h₀ := (isQueryBoundP_zero_iff (adv.main pk) (fun _ ↦ True)).2
    (allQueriesSatisfy_of_forall (fun _ ↦ trivial) _)
  simp only [not_true_eq_false] at h₀
  refine IsQueryBoundP.simulateQ_of_step h₀ (fun _ h ↦ h.elim) ?_
  rintro (t | m) -
  · simp only [QueryImpl.addLift_def, QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply]
    exact IsQueryBoundP.liftComp_subSpec (fun _ ↦ Iff.rfl)
      ((isQueryBoundP_zero_iff (G t) allowed).2 (hG t))
  · simp only [QueryImpl.addLift_def, QueryImpl.add_apply_inr, QueryImpl.liftTarget_apply]
    exact IsQueryBoundP.liftComp_subSpec (q := fun t ↦ ¬Sum.elim allowed (fun _ ↦ True) t)
      (p := fun _ ↦ False) (fun _ ↦ iff_of_false not_false (not_not_intro trivial)) (by simp)

/-- An adversary whose ambient oracles are interpreted through `G` makes at most as many signing
queries as a budget `n` of the adversary for a predicate `p` holding at every signing query: its
signing queries are passed on unchanged and each `G t` makes none. -/
theorem isQueryBoundP_mapOracles_main_isRight {sigAlg : SignatureAlg (OracleComp spec) M PK SK S}
    (adv : UnforgeableAdversary sigAlg) (hp : ∀ msg, p (.inr msg)) (pk : PK)
    (hadv : IsQueryBoundP (adv.main pk) p n) :
    IsQueryBoundP ((adv.mapOracles G (sigAlg' := sigAlg')).main pk) (fun t ↦ t.isRight = true)
      n := by
  rw [UnforgeableAdversary.mapOracles_main]
  refine hadv.simulateQ_of_step (fun t _ ↦ ?_) fun t ht ↦ ?_ <;> rcases t with t | m <;>
    simp only [QueryImpl.addLift_def, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr,
      QueryImpl.liftTarget_apply]
  · exact (IsQueryBoundP.liftComp_subSpec (p := fun _ ↦ False) (fun _ ↦ by simp; rfl)
      (isQueryBoundP_false (G t) 0)).mono zero_le_one
  · exact IsQueryBoundP.liftComp_subSpec (p := fun _ ↦ True) (fun _ ↦ by simp; rfl)
      ((isQueryBoundP_query_iff _ _ _).2 fun _ ↦ Nat.one_pos)
  · exact IsQueryBoundP.liftComp_subSpec (p := fun _ ↦ False) (fun _ ↦ by simp; rfl)
      (isQueryBoundP_false (G t) 0)
  · exact (ht (hp m)).elim

end MapOracles

/-! ## The tagged experiment -/

variable {K : Type} {sigAlg : SignatureAlg (OracleComp spec) M PK SK S}

/-- Forgetting the tags of the experiment of the scheme tagged `k₀` against the adversary tagged
`k₁` gives the unforgeability experiment. -/
theorem simulateQ_untag_unforgeableExperiment_tagWith (k₀ k₁ : K)
    (adv : UnforgeableAdversary sigAlg) :
    simulateQ untag (unforgeableExperiment (sigAlg := sigAlg.map (simulateQ' (tagWith k₀)))
      (adv.mapOracles (tagWith k₁))) = unforgeableExperiment adv := by
  rw [simulateQ_unforgeableExperiment, UnforgeableAdversary.mapOracles_mapOracles,
    map_simulateQ'_map_simulateQ', untag_comp_tagWith, untag_comp_tagWith, map_simulateQ'_id',
    UnforgeableAdversary.mapOracles_id']

/-- A budget `n` of the adversary for `p` is a budget `n` of the tagged experiment for every
predicate `q` that no `k₀`-tagged query satisfies and whose `k₁`-tagged queries are ambient
`p`-queries. -/
theorem isQueryBoundP_unforgeableExperiment_tagWith {k₀ k₁ : K} {p : ι ⊕ M → Prop}
    [DecidablePred p] {q : K × ι → Prop} [DecidablePred q] (hq₀ : ∀ t, ¬ q (k₀, t))
    (hq₁ : ∀ t, q (k₁, t) → p (.inl t)) {adv : UnforgeableAdversary sigAlg} {n : ℕ}
    (hadv : ∀ pk, IsQueryBoundP (adv.main pk) p n) :
    IsQueryBoundP (unforgeableExperiment (sigAlg := sigAlg.map (simulateQ' (tagWith k₀)))
      (adv.mapOracles (tagWith k₁))) q n :=
  isQueryBoundP_unforgeableExperiment_mapOracles _ hadv (fun _ _ => by simp)
    (fun t hp => by simpa using fun h => hp (hq₁ t h)) (isQueryBoundP_simulateQ_tagWith_zero hq₀ _)
    (fun _ _ _ => isQueryBoundP_simulateQ_tagWith_zero hq₀ _)
    fun _ _ _ => isQueryBoundP_simulateQ_tagWith_zero hq₀ _

end SignatureAlg
