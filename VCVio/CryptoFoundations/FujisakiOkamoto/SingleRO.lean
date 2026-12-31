/-
Copyright (c) 2026 Skas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skas
-/

module
public import VCVio.CryptoFoundations.FujisakiOkamoto.Composed

/-!
# Single-RO versus two-RO Fujisaki-Okamoto IND-CCA

The single-RO variant `FujisakiOkamoto.singleRO` answers the key-derivation and coin queries
of one encapsulation with a single random oracle `(pkh pk, m) ↦ (r, k)`. For the identity
key-derivation input `kdInput m _ = m`, the two-RO variant `UTransform pke (fun m _ => m)` answers
the same two derivations with independent random oracles on `m`.

This file defines the translation `singleToTwoRO pkh adv`, which runs a single-RO IND-CCA
adversary against the two-RO oracle world. Queries at the prefix `pkh pk` of the public key are
forwarded to the two-RO oracles; all other prefixes are answered by a lazy cache held in the
adversary state.

## Main definitions

* `FujisakiOkamoto.singleToTwoHash`, `singleToTwoImpl`: the query handlers of the translation.
* `FujisakiOkamoto.singleToTwoRO`: the translated two-RO IND-CCA adversary.

## Main statements

* `FujisakiOkamoto.singleToTwoRO_makesAtMostQueries`: the translated adversary makes at most
  twice its single-RO hash budget of two-RO hash queries, and the same decapsulation budget.
* `FujisakiOkamoto.singleRO_IND_CCA_Advantage_eq`: the single-RO IND-CCA advantage equals the
  two-RO IND-CCA advantage of `singleToTwoRO pkh adv`.
-/

public section

open OracleComp OracleSpec ENNReal

namespace FujisakiOkamoto

variable {PKHash M PK SK R C K : Type}

/-- The two-RO oracle world with key-derivation input equal to the message. -/
abbrev TwoROSpec (M R K : Type) := UTransform.oracleSpec M R M K

/-- The hash-query summand `.inl (.inr _)` of a domain `(unif ⊕ hash) ⊕ C`. Named so that the
single-RO and two-RO statements share one predicate. -/
@[expose]
def IsHashQuery {U H C : Type} (u : (U ⊕ H) ⊕ C) : Prop := u matches .inl (.inr _)

instance {U H C : Type} : DecidablePred (IsHashQuery (U := U) (H := H) (C := C)) :=
  fun u => by unfold IsHashQuery; infer_instance

/-- The decapsulation summand `.inr _` of a domain `_ ⊕ C`. -/
@[expose]
def IsDecQuery {X Y : Type} (u : X ⊕ Y) : Prop := u matches .inr _

instance {X Y : Type} : DecidablePred (IsDecQuery (X := X) (Y := Y)) :=
  fun u => by unfold IsDecQuery; infer_instance

/-- Answers a single-RO hash query `(p, m)`. A query at the forwarded prefix `pstar` is answered
by the two-RO coin and key oracles on `m`; any other prefix is answered by the lazy cache. -/
@[expose, simps -isSimp]
def singleToTwoHash {m : Type → Type} [Monad m] [MonadLiftT ProbComp m]
    [HasQuery (M →ₒ R) m] [HasQuery (M →ₒ K) m]
    [DecidableEq PKHash] [DecidableEq M] [SampleableType R] [SampleableType K]
    (pstar : PKHash) :
    QueryImpl (singleROHashOracleSpec PKHash M R K)
      (StateT (SingleROQueryCache PKHash M R K) m) where
  toFun inp := do
    if inp.1 = pstar then
      let r ← (HasQuery.query (spec := M →ₒ R) (m := m) inp.2 : m R)
      let k ← (HasQuery.query (spec := M →ₒ K) (m := m) inp.2 : m K)
      return (r, k)
    else
      let cache ← get
      match cache inp with
      | some out => return out
      | none =>
          let r ← (($ᵗ R : ProbComp R) : m R)
          let k ← (($ᵗ K : ProbComp K) : m K)
          set (cache.cacheQuery inp (r, k))
          return (r, k)

/-- Query handler of the translated adversary: unrestricted randomness and decapsulation pass
through, and single-RO hash queries are answered by `singleToTwoHash`. -/
@[expose]
def singleToTwoImpl {m : Type → Type} [Monad m] [MonadLiftT ProbComp m]
    [HasQuery (M →ₒ R) m] [HasQuery (M →ₒ K) m] [HasQuery (C →ₒ Option K) m]
    [DecidableEq PKHash] [DecidableEq M] [SampleableType R] [SampleableType K] (pstar : PKHash) :
    QueryImpl (singleROOracleSpec PKHash M R K + (C →ₒ Option K))
      (StateT (SingleROQueryCache PKHash M R K) m) :=
  QueryImpl.add
    (QueryImpl.add
      ⟨fun u => (liftM (query u : ProbComp _) : StateT _ m _)⟩
      (singleToTwoHash (M := M) (R := R) (K := K) pstar))
    ⟨fun c => (HasQuery.query (spec := C →ₒ Option K) (m := m) c : StateT _ m _)⟩

/-- The translated two-RO IND-CCA adversary. Its state carries the lazy cache for the prefixes
other than `pkh pk`, the forwarded prefix `pkh pk`, and the state of the single-RO adversary. -/
@[expose]
def singleToTwoRO
    (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C)
    (pkh : PK → PKHash) (policy : RejectionPolicy K C)
    [DecidableEq PKHash] [DecidableEq M] [DecidableEq C]
    [SampleableType M] [SampleableType R] [SampleableType K]
    (adv : (singleRO (M := M) (C := C) (R := R) (K := K) pke pkh policy).IND_CCA_Adversary) :
    (UTransform (m := OracleComp (TwoROSpec M R K)) pke (fun m _ => m) policy).IND_CCA_Adversary
    where
  State := SingleROQueryCache PKHash M R K × PKHash × adv.State
  preChallenge pk := do
    let (st, cache) ← (simulateQ
      (singleToTwoImpl (m := OracleComp (TwoROSpec M R K + (C →ₒ Option K))) (pkh pk))
      (adv.preChallenge pk)).run ∅
    return (cache, pkh pk, st)
  postChallenge := fun (cache, pstar, st) cStar k => do
    let (b, _) ← (simulateQ
      (singleToTwoImpl (m := OracleComp (TwoROSpec M R K + (C →ₒ Option K))) pstar)
      (adv.postChallenge st cStar k)).run cache
    return b

/-- Weighted transfer of a predicate-targeted bound through a `StateT` handler. Suppose a source
`p`-query is answered with at most `k` target `q`-queries, and other source queries with none.
Then a program with at most `n` source `p`-queries is answered with at most `k * n` target
`q`-queries. This is `IsQueryBoundP.simulateQ_run_StateT_of_step` with weight `k` in place of
`1`. -/
theorem isQueryBoundP_simulateQ_run_weighted {ι ι' : Type} {spec : OracleSpec ι}
    {spec' : OracleSpec ι'} {σ α : Type} {p : ι → Prop} [DecidablePred p]
    {q : ι' → Prop} [DecidablePred q] {k : ℕ}
    {impl : QueryImpl spec (StateT σ (OracleComp spec'))}
    {oa : OracleComp spec α} {n : ℕ}
    (h : IsQueryBoundP oa p n)
    (hstep : ∀ t s, IsQueryBoundP ((impl t).run s) q (if p t then k else 0))
    (s : σ) :
    IsQueryBoundP ((simulateQ impl oa).run s) q (k * n) := by
  rw [isQueryBoundP_def]
  refine IsQueryBound.simulateQ_run_of_step (canQuery := fun t b => ¬ p t ∨ 0 < b)
    (cost := fun t b => if p t then b - 1 else b)
    (canQuery' := fun t b => ¬ q t ∨ 0 < b) (cost' := fun t b => if q t then b - 1 else b)
    (combine := (· + ·)) (mapBudget := (k * ·))
    (stepBudget := fun t _ => if p t then k else 0) ((isQueryBoundP_def _ _ _).1 h) ?_
    (fun t _ s _ => (isQueryBoundP_def _ _ _).1 (hstep t s)) ?_ s
  · intro γ δ oa' ob b₁ b₂ h₁ h₂
    refine isQueryBound_bind (· + ·) (fun t b₁' b₂' b hb => ?_)
      (fun t b₁' b₂' b hb => ?_) h₁ h₂
    · by_cases hq : q t <;> simp_all
    · by_cases hq : q t
      · simp_all
        omega
      · simp_all
  · intro t b hb
    by_cases hp : p t
    · have hb' : 0 < b := hb.resolve_left (not_not.mpr hp)
      obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
      simp only [hp, ite_true, Nat.add_sub_cancel]
      ring
    · simp only [hp, ite_false, zero_add]

/-- A `ProbComp` computation lifted into the two-RO target world makes no query at an index
`p` that is false on the unrestricted-randomness indices. -/
theorem isQueryBoundP_liftM_probComp {α : Type}
    (p : (TwoROSpec M R K + (C →ₒ Option K)).Domain → Prop) [DecidablePred p]
    (hp : ∀ n : ℕ, ¬ p (.inl (.inl n))) (oa : ProbComp α) :
    IsQueryBoundP (liftM oa : OracleComp (TwoROSpec M R K + (C →ₒ Option K)) α) p 0 := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact isQueryBoundP_pure _ _ _
  | query_bind n k ih =>
    simp only [liftM_bind]
    exact isQueryBoundP_bind_zero _ _
      ((isQueryBoundP_query_iff (spec := TwoROSpec M R K + (C →ₒ Option K)) p
        (.inl (.inl n)) 0).2 fun h => absurd h (hp n)) ih

/-- A query to a sub-spec, lifted into the combined target spec, costs one `q`-query when every
lifted query satisfies `q`. -/
theorem isQueryBoundP_liftM_subSpec_query {ι τ : Type} {spec : OracleSpec.{0, 0} ι}
    {superSpec : OracleSpec.{0, 0} τ} [h : spec ⊂ₒ superSpec] {q : superSpec.Domain → Prop}
    [DecidablePred q] (hq : ∀ t, q (h.onQuery t)) (t : spec.Domain) :
    IsQueryBoundP (liftM (spec.query t) : OracleComp superSpec (spec.Range t)) q 1 := by
  have hoa : IsQueryBoundP (liftM (spec.query t) : OracleComp spec (spec.Range t))
      (fun _ => True) 1 :=
    (isQueryBoundP_query_iff (spec := spec) (fun _ => True) t 1).2 fun _ => by omega
  have := IsQueryBoundP.liftComp_subSpec (superSpec := superSpec) (p := fun _ => True) (q := q)
    (fun t' => iff_of_true trivial (hq t')) hoa
  rwa [liftComp_liftM_query] at this

/-- A single-RO hash query costs at most two two-RO hash queries: the forwarded prefix `pstar`
makes one coin query and one key query, and every other prefix makes none. -/
theorem singleToTwoImpl_hash_step [DecidableEq PKHash] [DecidableEq M]
    [SampleableType R] [SampleableType K] (pstar : PKHash)
    (t : (singleROOracleSpec PKHash M R K + (C →ₒ Option K)).Domain)
    (s : SingleROQueryCache PKHash M R K) :
    IsQueryBoundP
      ((singleToTwoImpl (m := OracleComp (TwoROSpec M R K + (C →ₒ Option K))) pstar t).run s)
      IsHashQuery
      (if IsHashQuery t then 2 else 0) := by
  rcases t with (n | ⟨p, m⟩) | c
  · simp only [singleToTwoImpl, QueryImpl.add_apply_eq, QueryImpl.add_apply_inl,
      StateT.run_monadLift]
    exact (isQueryBoundP_bind (n := 0) (m := 0)
      (isQueryBoundP_liftM_probComp _ (fun k => by simp [IsHashQuery]) _)
        fun _ _ => by simp).mono (by simp)
  · by_cases hp : p = pstar
    · subst hp
      simp only [singleToTwoImpl, QueryImpl.add_apply_eq, QueryImpl.add_apply_inl,
        QueryImpl.add_apply_inr, singleToTwoHash, ite_true, StateT.run_bind,
        StateT.run_monadLift, HasQuery.instOfMonadLift_query, monadLift_self]
      refine isQueryBoundP_bind (n := 1) (m := 1) ?_ fun _ _ => ?_
      · exact isQueryBoundP_bind (n := 1) (m := 0)
          ((isQueryBoundP_query_iff (spec := TwoROSpec M R K + (C →ₒ Option K)) _
            (.inl (.inr (.inl m))) 1).2 fun _ => Nat.one_pos) fun _ _ => by simp
      · refine isQueryBoundP_bind (n := 1) (m := 0) ?_ fun _ _ => by simp
        exact isQueryBoundP_bind (n := 1) (m := 0)
          ((isQueryBoundP_query_iff (spec := TwoROSpec M R K + (C →ₒ Option K)) _
            (.inl (.inr (.inr m))) 1).2 fun _ => Nat.one_pos) fun _ _ => by simp
    · simp only [singleToTwoImpl, QueryImpl.add_apply_eq, QueryImpl.add_apply_inl,
        QueryImpl.add_apply_inr, singleToTwoHash, hp, ite_false, StateT.run_bind,
        StateT.run_get, pure_bind]
      refine IsQueryBoundP.mono ?_ (Nat.zero_le _)
      split
      · simp only [StateT.run_pure]
        exact isQueryBoundP_pure _ _ _
      · simp only [StateT.run_bind, StateT.run_monadLift, StateT.run_set, StateT.run_pure,
          pure_bind, monadLift_self]
        repeat' first | apply isQueryBoundP_bind_zero | intro _
        all_goals first
          | exact isQueryBoundP_pure _ _ _
          | (apply isQueryBoundP_liftM_probComp; intro n h
             dsimp only [IsHashQuery, IsDecQuery] at h
             cases h)
  · simp only [singleToTwoImpl, QueryImpl.add_apply_eq, QueryImpl.add_apply_inr,
      StateT.run_monadLift, HasQuery.instOfMonadLift_query, monadLift_self]
    refine IsQueryBoundP.mono ?_ (Nat.zero_le _)
    refine isQueryBoundP_bind_zero _ _ ?_ fun _ => isQueryBoundP_pure _ _ _
    refine (isQueryBoundP_query_iff (spec := TwoROSpec M R K + (C →ₒ Option K)) _ (.inr c) 0).2 ?_
    intro h
    dsimp only [IsHashQuery, IsDecQuery] at h
    cases h

/-- A single-RO decapsulation query costs one two-RO decapsulation query, and a single-RO hash
query costs no two-RO decapsulation query. -/
theorem singleToTwoImpl_dec_step [DecidableEq PKHash] [DecidableEq M]
    [SampleableType R] [SampleableType K] (pstar : PKHash)
    (t : (singleROOracleSpec PKHash M R K + (C →ₒ Option K)).Domain)
    (s : SingleROQueryCache PKHash M R K) :
    IsQueryBoundP
      ((singleToTwoImpl (m := OracleComp (TwoROSpec M R K + (C →ₒ Option K))) pstar t).run s)
      IsDecQuery
      (if IsDecQuery t then 1 else 0) := by
  rcases t with (n | ⟨p, m⟩) | c
  · simp only [singleToTwoImpl, QueryImpl.add_apply_eq, QueryImpl.add_apply_inl,
      StateT.run_monadLift]
    exact (isQueryBoundP_bind (n := 0) (m := 0)
      (isQueryBoundP_liftM_probComp _ (fun k => by simp [IsDecQuery]) _)
        fun _ _ => by simp).mono (by simp)
  · by_cases hp : p = pstar
    · subst hp
      simp only [singleToTwoImpl, QueryImpl.add_apply_eq, QueryImpl.add_apply_inl,
        QueryImpl.add_apply_inr, singleToTwoHash, ite_true, StateT.run_bind,
        StateT.run_monadLift, HasQuery.instOfMonadLift_query, monadLift_self]
      refine IsQueryBoundP.mono ?_ (Nat.zero_le _)
      repeat' first | apply isQueryBoundP_bind_zero | intro _
      all_goals first
          | exact isQueryBoundP_pure _ _ _
          | (refine (isQueryBoundP_query_iff (spec := TwoROSpec M R K + (C →ₒ Option K)) _ _ 0).2 ?_
             intro h
             dsimp only [IsHashQuery, IsDecQuery] at h
             cases h)
    · simp only [singleToTwoImpl, QueryImpl.add_apply_eq, QueryImpl.add_apply_inl,
        QueryImpl.add_apply_inr, singleToTwoHash, hp, ite_false, StateT.run_bind,
        StateT.run_get, pure_bind]
      refine IsQueryBoundP.mono ?_ (Nat.zero_le _)
      split
      · simp only [StateT.run_pure]
        exact isQueryBoundP_pure _ _ _
      · simp only [StateT.run_bind, StateT.run_monadLift, StateT.run_set, StateT.run_pure,
          pure_bind, monadLift_self]
        repeat' first | apply isQueryBoundP_bind_zero | intro _
        all_goals first
          | exact isQueryBoundP_pure _ _ _
          | (apply isQueryBoundP_liftM_probComp; intro n h
             dsimp only [IsHashQuery, IsDecQuery] at h
             cases h)
  · simp only [singleToTwoImpl, QueryImpl.add_apply_eq, QueryImpl.add_apply_inr,
      StateT.run_monadLift, HasQuery.instOfMonadLift_query, monadLift_self]
    refine IsQueryBoundP.mono
      (isQueryBoundP_bind (n := 1) (m := 0) ?_ fun _ _ => isQueryBoundP_pure _ _ _)
      (by simp [IsDecQuery])
    exact (isQueryBoundP_query_iff (spec := TwoROSpec M R K + (C →ₒ Option K)) _ (.inr c) 1).2
      fun _ => Nat.one_pos

/-- Both budgets of a single-RO computation transfer through the translation handler: hash
queries cost at most twice their count, and decapsulation queries cost their count. -/
theorem singleToTwo_run_bounds {α : Type} [DecidableEq PKHash] [DecidableEq M]
    [SampleableType R] [SampleableType K] (pstar : PKHash)
    (oa : OracleComp (singleROOracleSpec PKHash M R K + (C →ₒ Option K)) α)
    (s : SingleROQueryCache PKHash M R K) {qH qD : ℕ}
    (hH : IsQueryBoundP oa IsHashQuery qH)
    (hD : IsQueryBoundP oa IsDecQuery qD) :
    IsQueryBoundP ((simulateQ (singleToTwoImpl (m := OracleComp (TwoROSpec M R K + (C →ₒ Option K)))
        pstar) oa).run s) IsHashQuery (2 * qH) ∧
    IsQueryBoundP ((simulateQ (singleToTwoImpl (m := OracleComp (TwoROSpec M R K + (C →ₒ Option K)))
        pstar) oa).run s) IsDecQuery qD :=
  ⟨isQueryBoundP_simulateQ_run_weighted (k := 2) hH
      (singleToTwoImpl_hash_step (M := M) (R := R) (K := K) (C := C) pstar) s,
    (isQueryBoundP_simulateQ_run_weighted (k := 1) hD
      (singleToTwoImpl_dec_step (M := M) (R := R) (K := K) (C := C) pstar) s).mono
      (le_of_eq (Nat.one_mul _))⟩

/-- Phase-split query budgets of a single-RO IND-CCA adversary: at most `qH₁` hash and `qD₁`
decapsulation queries before the challenge, and `qH₂` hash and `qD₂` decapsulation queries after
it. Hash queries are the `IsHashQuery` summand and decapsulation queries the `IsDecQuery`
summand. -/
@[expose]
def singleRO_IND_CCA_MakesAtMostQueries
    {pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C} {pkh : PK → PKHash}
    {policy : RejectionPolicy K C}
    [DecidableEq PKHash] [DecidableEq M] [DecidableEq C]
    [SampleableType M] [SampleableType R] [SampleableType K]
    (adv : (singleRO (M := M) (C := C) (R := R) (K := K) pke pkh policy).IND_CCA_Adversary)
    (qH₁ qD₁ qH₂ qD₂ : ℕ) : Prop :=
  (∀ pk, (adv.preChallenge pk).IsQueryBoundP IsHashQuery qH₁ ∧
      (adv.preChallenge pk).IsQueryBoundP IsDecQuery qD₁) ∧
    (∀ st cStar k, (adv.postChallenge st cStar k).IsQueryBoundP IsHashQuery qH₂ ∧
      (adv.postChallenge st cStar k).IsQueryBoundP IsDecQuery qD₂)

-- The name extends `IND_CCA_MakesAtMostQueries`, the two-RO budget it restates.
attribute [nolint defsWithUnderscore] singleRO_IND_CCA_MakesAtMostQueries

/-- The translated adversary makes at most `2 * qH` two-RO hash queries before and after the
challenge, since a forwarded single-RO query costs one coin query and one key query. -/
theorem singleToTwoRO_makesAtMostQueries
    (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C)
    (pkh : PK → PKHash) (policy : RejectionPolicy K C)
    [DecidableEq PKHash] [DecidableEq M] [DecidableEq C]
    [SampleableType M] [SampleableType R] [SampleableType K]
    (adv : (singleRO (M := M) (C := C) (R := R) (K := K) pke pkh policy).IND_CCA_Adversary)
    {qH₁ qD₁ qH₂ qD₂ : ℕ}
    (hq : singleRO_IND_CCA_MakesAtMostQueries adv qH₁ qD₁ qH₂ qD₂) :
    (∀ pk, ((singleToTwoRO pke pkh policy adv).preChallenge pk).IsQueryBoundP
        IsHashQuery (2 * qH₁) ∧
      ((singleToTwoRO pke pkh policy adv).preChallenge pk).IsQueryBoundP
        IsDecQuery qD₁) ∧
    (∀ st cStar k, ((singleToTwoRO pke pkh policy adv).postChallenge st cStar k).IsQueryBoundP
        IsHashQuery (2 * qH₂) ∧
      ((singleToTwoRO pke pkh policy adv).postChallenge st cStar k).IsQueryBoundP
        IsDecQuery qD₂) := by
  unfold singleRO_IND_CCA_MakesAtMostQueries at hq
  refine ⟨fun pk => ?_, fun ⟨cache, pstar, st⟩ cStar k => ?_⟩
  · obtain ⟨h1, h2⟩ := singleToTwo_run_bounds (pkh pk) (adv.preChallenge pk) ∅
      (hq.1 pk).1 (hq.1 pk).2
    refine ⟨IsQueryBoundP.mono (isQueryBoundP_bind (m := 0) h1 ?_) (le_of_eq (Nat.add_zero _)),
      IsQueryBoundP.mono (isQueryBoundP_bind (m := 0) h2 ?_) (le_of_eq (Nat.add_zero _))⟩ <;>
      (intro x _; obtain ⟨_, _⟩ := x; exact isQueryBoundP_pure _ _ _)
  · obtain ⟨h1, h2⟩ := singleToTwo_run_bounds pstar (adv.postChallenge st cStar k) cache
      (hq.2 st cStar k).1 (hq.2 st cStar k).2
    refine ⟨IsQueryBoundP.mono (isQueryBoundP_bind (m := 0) h1 ?_) (le_of_eq (Nat.add_zero _)),
      IsQueryBoundP.mono (isQueryBoundP_bind (m := 0) h2 ?_) (le_of_eq (Nat.add_zero _))⟩ <;>
      (intro x _; obtain ⟨_, _⟩ := x; exact isQueryBoundP_pure _ _ _)

/-- The translated adversary of `singleToTwoRO` for the implicit-rejection policy
`implicitRejection prf` makes at most `2 * qH₁` and `2 * qH₂` two-RO hash queries, with the same
decapsulation budgets. Its conclusion is the budget predicate of
`UTransformSecurity.IND_CCA_Advantage_le`, so the composed FO bound takes it directly. -/
theorem singleToTwoRO_IND_CCA_MakesAtMostQueries {KPRF : Type}
    (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C)
    (pkh : PK → PKHash) {prf : PRFScheme KPRF C K}
    [DecidableEq PKHash] [DecidableEq M] [DecidableEq C]
    [SampleableType M] [SampleableType R] [SampleableType K]
    (adv : (singleRO (M := M) (C := C) (R := R) (K := K) pke pkh
      (implicitRejection prf)).IND_CCA_Adversary)
    {qH₁ qD₁ qH₂ qD₂ : ℕ}
    (hq : singleRO_IND_CCA_MakesAtMostQueries adv qH₁ qD₁ qH₂ qD₂) :
    UTransformSecurity.IND_CCA_MakesAtMostQueries (pke := pke) (prf := prf)
      (singleToTwoRO pke pkh (implicitRejection prf) adv) (2 * qH₁) qD₁ (2 * qH₂) qD₂ := by
  obtain ⟨h₁, h₂⟩ := singleToTwoRO_makesAtMostQueries pke pkh (implicitRejection prf) adv hq
  classical
  unfold UTransformSecurity.IND_CCA_MakesAtMostQueries
  refine ⟨fun pk => ⟨?_, ?_⟩, fun st cStar k => ⟨?_, ?_⟩⟩
  · exact (isQueryBoundP_congr_pred fun t => by
      rcases t with (_ | _) | _ <;> simp [IsHashQuery]).mp (h₁ pk).1
  · exact (isQueryBoundP_congr_pred fun t => by
      rcases t with (_ | _) | _ <;> simp [IsDecQuery]).mp (h₁ pk).2
  · exact (isQueryBoundP_congr_pred fun t => by
      rcases t with (_ | _) | _ <;> simp [IsHashQuery]).mp (h₂ st cStar k).1
  · exact (isQueryBoundP_congr_pred fun t => by
      rcases t with (_ | _) | _ <;> simp [IsDecQuery]).mp (h₂ st cStar k).2

/-! ## Exactness of the translation

The proof of `singleRO_IND_CCA_Advantage_eq` compares the two games in two steps.

1. In the two-RO world, a coin query at a fresh message may also draw the key of that message
   ahead of its first key query. This eager world has the output distribution of the lazy
   two-RO runtime (`twoROEagerImpl_evalDistEq_twoROLazyImpl`), because a lazily drawn key that
   no query has read is a fresh uniform value.
2. In the eager world, the coin and key caches have the same domain whenever the adversary runs
   through `singleToTwoImpl`. The single-RO cache is then a function of the two-RO caches and the
   translation cache (`mergeCache`). At the forwarded prefix, a pair `(r, k)` is the coin and the
   key of the message; any other prefix reads the translation cache. Each step of the
   single-RO game has the distribution of the matching step of the eager two-RO game mapped along
   this merge (`game_evalDistEq`).
-/

/-! ### Eager key sampling in the two-RO world -/

section eager

variable [DecidableEq M] [SampleableType R] [SampleableType K]

/-- The query handler of `UTransform.runtime` for the derivation input `kdInput m _ = m`:
uniform queries are sampled, and coin and key queries use the two lazy caches. -/
private noncomputable abbrev twoROLazyImpl :
    QueryImpl (TwoROSpec M R K) (StateT (UTransform.QueryCache M R M K) ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT (UTransform.QueryCache M R M K) ProbComp) +
    UTransform.queryImpl (M := M) (R := R) (KD := M) (K := K)

private lemma twoROLazyImpl_run_unif (n : ℕ) (s : UTransform.QueryCache M R M K) :
    ((twoROLazyImpl (M := M) (R := R) (K := K)) (.inl n)).run s =
      (fun u => (u, s)) <$> (unifSpec.query n : ProbComp _) := by
  simp [twoROLazyImpl]

private lemma twoROLazyImpl_run_coin (m : M) (s : UTransform.QueryCache M R M K) :
    ((twoROLazyImpl (M := M) (R := R) (K := K)) (.inr (.inl m))).run s = (match s.1 m with
      | some r => pure (r, s)
      | none => (fun r => (r, (s.1.cacheQuery m r, s.2))) <$> ($ᵗ R : ProbComp R)) := by
  rcases hc : s.1 m with _ | r <;> simp [twoROLazyImpl, UTransform.queryImpl, hc]

private lemma twoROLazyImpl_run_key (m : M) (s : UTransform.QueryCache M R M K) :
    ((twoROLazyImpl (M := M) (R := R) (K := K)) (.inr (.inr m))).run s = (match s.2 m with
      | some k => pure (k, s)
      | none => (fun k => (k, (s.1, s.2.cacheQuery m k))) <$> ($ᵗ K : ProbComp K)) := by
  rcases hc : s.2 m with _ | k <;> simp [twoROLazyImpl, UTransform.queryImpl, hc]

/-- Drawing the key of a message whose key is not cached before the run of the lazy two-RO
handler does not change the output distribution. -/
private theorem twoROLazyImpl_prepend_key {α : Type} (oa : OracleComp (TwoROSpec M R K) α)
    (s : UTransform.QueryCache M R M K) (m : M) (h : s.2 m = none) :
    Prod.fst <$> (simulateQ twoROLazyImpl oa).run s =ᵈ
      (do let k ← ($ᵗ K : ProbComp K)
          Prod.fst <$> (simulateQ twoROLazyImpl oa).run (s.1, s.2.cacheQuery m k)) := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, map_pure]
    exact (OracleComp.EvalDistEq.bind_const _ _).symm
  | query_bind t next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    rcases t with n | m' | m'
    · simp only [twoROLazyImpl_run_unif, bind_map_left]
      exact (EvalDistEq.bind_right _ fun u => ih u s h).trans
        (OracleComp.EvalDistEq.bind_bind_swap _ _ _)
    · simp only [twoROLazyImpl_run_coin]
      rcases s.1 m' with _ | r
      · simp only [bind_map_left]
        exact (EvalDistEq.bind_right _ fun u => ih u (s.1.cacheQuery m' u, s.2) h).trans
          (OracleComp.EvalDistEq.bind_bind_swap _ _ _)
      · simp only [pure_bind]
        exact ih r s h
    · simp only [twoROLazyImpl_run_key]
      by_cases hm : m' = m
      · subst hm
        simp only [h, bind_map_left, QueryCache.cacheQuery_self, pure_bind]
        exact EvalDistEq.rfl
      · rcases hc : s.2 m' with _ | v
        · simp only [bind_map_left, QueryCache.cacheQuery_of_ne _ _ hm, hc]
          refine (EvalDistEq.bind_right _ fun v => ih v _ ?_).trans
            ((OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans
              (EvalDistEq.bind_right _ fun k => ?_))
          · rw [QueryCache.cacheQuery_of_ne _ _ (Ne.symm hm)]
            exact h
          · simp only [QueryCache.cacheQuery_comm _ hm]
            exact EvalDistEq.rfl
        · simp only [pure_bind, QueryCache.cacheQuery_of_ne _ _ hm, hc]
          exact ih v s h

/-- The coin oracle of the eager two-RO world. A coin query at a message with no cached coin
draws the coin and, if the key of the message is not cached either, also draws and caches the
key. A cached coin is returned unchanged. -/
@[simps]
private def eagerCoinOracleImpl :
    QueryImpl (M →ₒ R) (StateT (UTransform.QueryCache M R M K) ProbComp) where
  toFun msg := do
    let st ← get
    match st.1 msg with
    | some r => return r
    | none =>
        let r ← ($ᵗ R : ProbComp R)
        match st.2 msg with
        | some _ =>
            set (st.1.cacheQuery msg r, st.2)
            return r
        | none =>
            let k ← ($ᵗ K : ProbComp K)
            set (st.1.cacheQuery msg r, st.2.cacheQuery msg k)
            return r

/-- The query handler of the eager two-RO world: `twoROLazyImpl` with the coin oracle replaced
by `eagerCoinOracleImpl`. -/
private noncomputable abbrev twoROEagerImpl :
    QueryImpl (TwoROSpec M R K) (StateT (UTransform.QueryCache M R M K) ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT (UTransform.QueryCache M R M K) ProbComp) +
    (eagerCoinOracleImpl (M := M) (R := R) (K := K) +
      UTransform.keyOracleImpl (M := M) (R := R) (KD := M) (K := K))

private lemma twoROEagerImpl_run_unif (n : ℕ) (s : UTransform.QueryCache M R M K) :
    ((twoROEagerImpl (M := M) (R := R) (K := K)) (.inl n)).run s =
      (fun u => (u, s)) <$> (unifSpec.query n : ProbComp _) := by
  simp [twoROEagerImpl]

private lemma twoROEagerImpl_run_key (m : M) (s : UTransform.QueryCache M R M K) :
    ((twoROEagerImpl (M := M) (R := R) (K := K)) (.inr (.inr m))).run s =
      ((twoROLazyImpl (M := M) (R := R) (K := K)) (.inr (.inr m))).run s := by
  simp [twoROEagerImpl, twoROLazyImpl, UTransform.queryImpl]

private lemma twoROEagerImpl_run_coin (m : M) (s : UTransform.QueryCache M R M K) :
    ((twoROEagerImpl (M := M) (R := R) (K := K)) (.inr (.inl m))).run s =
      (match s.1 m, s.2 m with
      | some r, _ => pure (r, s)
      | none, some _ => (fun r => (r, (s.1.cacheQuery m r, s.2))) <$> ($ᵗ R : ProbComp R)
      | none, none => do
          let r ← ($ᵗ R : ProbComp R)
          let k ← ($ᵗ K : ProbComp K)
          pure (r, (s.1.cacheQuery m r, s.2.cacheQuery m k))) := by
  rcases hc : s.1 m with _ | r <;> rcases hk : s.2 m with _ | k <;>
    simp [twoROEagerImpl, hc, hk]

/-- The eager two-RO world and the lazy two-RO runtime give every computation the same output
distribution, from every state. -/
private theorem twoROEagerImpl_evalDistEq_twoROLazyImpl {α : Type}
    (oa : OracleComp (TwoROSpec M R K) α) (s : UTransform.QueryCache M R M K) :
    Prod.fst <$> (simulateQ twoROEagerImpl oa).run s =ᵈ
      Prod.fst <$> (simulateQ twoROLazyImpl oa).run s := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => exact EvalDistEq.rfl
  | query_bind t next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    rcases t with n | m | m
    · simp only [twoROEagerImpl_run_unif, twoROLazyImpl_run_unif, bind_map_left]
      exact EvalDistEq.bind_right _ fun u => ih u _
    · simp only [twoROEagerImpl_run_coin, twoROLazyImpl_run_coin]
      rcases s.1 m with _ | r
      · rcases hk : s.2 m with _ | k
        · simp only [bind_map_left, bind_assoc, pure_bind]
          refine EvalDistEq.bind_right _ fun r => ?_
          refine (EvalDistEq.bind_right _ fun k => ih r _).trans ?_
          exact (twoROLazyImpl_prepend_key (next r) (s.1.cacheQuery m r, s.2) m hk).symm
        · simp only [bind_map_left]
          exact EvalDistEq.bind_right _ fun r => ih r _
      · simp only [pure_bind]
        exact ih r s
    · simp only [twoROEagerImpl_run_key]
      exact EvalDistEq.bind_right _ fun u => ih u.1 u.2

/-- A `ProbComp` computation run through a state-oracle handler samples and keeps the state. -/
private lemma withStateOracle_liftM_run {ι : Type} {hashSpec : OracleSpec ι} {σ α : Type}
    (impl : QueryImpl hashSpec (StateT σ ProbComp)) (pc : ProbComp α) (s : σ) :
    (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + impl)
      (liftM pc : OracleComp (unifSpec + hashSpec) α)).run s = (·, s) <$> pc := by
  rw [← liftComp_eq_liftM, QueryImpl.simulateQ_add_liftComp_left, simulateQ_liftTarget]
  simp

private lemma twoROEagerImpl_liftM_run {α : Type}
    (dec : C → OracleComp (TwoROSpec M R K) (Option K)) (pc : ProbComp α)
    (s : UTransform.QueryCache M R M K) :
    (simulateQ twoROEagerImpl (simulateQ (QueryImpl.id' (TwoROSpec M R K) + QueryImpl.mk dec)
      (liftM pc : OracleComp (TwoROSpec M R K + (C →ₒ Option K)) α))).run s = (·, s) <$> pc := by
  rw [liftM_eq_liftComp_liftM (superSpec := TwoROSpec M R K),
    QueryImpl.simulateQ_add_liftComp_left, simulateQ_id']
  exact withStateOracle_liftM_run _ pc s

private lemma twoROEagerImpl_coin_query (dec : C → OracleComp (TwoROSpec M R K) (Option K))
    (m : M) :
    simulateQ twoROEagerImpl (simulateQ (QueryImpl.id' (TwoROSpec M R K) + QueryImpl.mk dec)
      (liftM ((M →ₒ R).query m) : OracleComp (TwoROSpec M R K + (C →ₒ Option K)) R)) =
      twoROEagerImpl (.inr (.inl m)) := by
  rw [show (liftM ((M →ₒ R).query m) : OracleComp (TwoROSpec M R K + (C →ₒ Option K)) R) =
    liftM ((TwoROSpec M R K + (C →ₒ Option K)).query (.inl (.inr (.inl m)))) from rfl]
  simp only [simulateQ_spec_query, QueryImpl.add_apply_inl, QueryImpl.id'_apply]

private lemma twoROEagerImpl_key_query (dec : C → OracleComp (TwoROSpec M R K) (Option K))
    (m : M) :
    simulateQ twoROEagerImpl (simulateQ (QueryImpl.id' (TwoROSpec M R K) + QueryImpl.mk dec)
      (liftM ((M →ₒ K).query m) : OracleComp (TwoROSpec M R K + (C →ₒ Option K)) K)) =
      twoROEagerImpl (.inr (.inr m)) := by
  rw [show (liftM ((M →ₒ K).query m) : OracleComp (TwoROSpec M R K + (C →ₒ Option K)) K) =
    liftM ((TwoROSpec M R K + (C →ₒ Option K)).query (.inl (.inr (.inr m)))) from rfl]
  simp only [simulateQ_spec_query, QueryImpl.add_apply_inl, QueryImpl.id'_apply]

private lemma twoROEagerImpl_hash_coin (m : M) :
    simulateQ (twoROEagerImpl (M := M) (R := R) (K := K))
      (liftM ((UTransform.hashOracleSpec M R M K).query (.inl m)) :
        OracleComp (TwoROSpec M R K) R) = twoROEagerImpl (.inr (.inl m)) := by
  rw [show (liftM ((UTransform.hashOracleSpec M R M K).query (.inl m)) :
    OracleComp (TwoROSpec M R K) R) = liftM ((TwoROSpec M R K).query (.inr (.inl m))) from rfl]
  simp only [simulateQ_spec_query]

private lemma twoROEagerImpl_hash_key (m : M) :
    simulateQ (twoROEagerImpl (M := M) (R := R) (K := K))
      (liftM ((UTransform.hashOracleSpec M R M K).query (.inr m)) :
        OracleComp (TwoROSpec M R K) K) = twoROEagerImpl (.inr (.inr m)) := by
  rw [show (liftM ((UTransform.hashOracleSpec M R M K).query (.inr m)) :
    OracleComp (TwoROSpec M R K) K) = liftM ((TwoROSpec M R K).query (.inr (.inr m))) from rfl]
  simp only [simulateQ_spec_query]

omit [DecidableEq M] [SampleableType R] [SampleableType K] in
private lemma decQuery_simulateQ (dec : C → OracleComp (TwoROSpec M R K) (Option K)) (c : C) :
    simulateQ (QueryImpl.id' (TwoROSpec M R K) + QueryImpl.mk dec)
      (liftM ((C →ₒ Option K).query c) : OracleComp (TwoROSpec M R K + (C →ₒ Option K)) _) =
      dec c := by
  rw [show (liftM ((C →ₒ Option K).query c) : OracleComp (TwoROSpec M R K + (C →ₒ Option K)) _) =
    liftM ((TwoROSpec M R K + (C →ₒ Option K)).query (.inr c)) from rfl]
  simp only [simulateQ_spec_query, QueryImpl.add_apply_inr]

end eager

/-! ### Couplings along a state map -/

/-- `y` simulates `x` along `Φ` under `I`: mapping the outputs of `y` by `Φ` gives the
distribution of `x`, and every possible output of `y` satisfies `I`. -/
private def Couples {α β : Type} (Φ : β → α) (I : β → Prop) (x : ProbComp α)
    (y : ProbComp β) : Prop :=
  Φ <$> y =ᵈ x ∧ ∀ z ∈ support y, I z

private theorem Couples.bind_evalDistEq {α β γ : Type} {Φ : β → α} {I : β → Prop}
    {x : ProbComp α} {y : ProbComp β} (h : Couples Φ I x y) {f : α → ProbComp γ}
    {g : β → ProbComp γ} (hfg : ∀ z, I z → g z =ᵈ f (Φ z)) : y >>= g =ᵈ x >>= f := by
  refine (OracleComp.EvalDistEq.bind_congr_of_support y fun z hz => hfg z (h.2 z hz)).trans ?_
  rw [← bind_map_left]
  exact h.1.bind_left f

private theorem Couples.bind {α β α' β' : Type} {Φ : β → α} {I : β → Prop} {x : ProbComp α}
    {y : ProbComp β} (h : Couples Φ I x y) {Φ' : β' → α'} {I' : β' → Prop}
    {f : α → ProbComp α'} {g : β → ProbComp β'}
    (hfg : ∀ z, I z → Couples Φ' I' (f (Φ z)) (g z)) : Couples Φ' I' (x >>= f) (y >>= g) := by
  refine ⟨?_, fun w hw => ?_⟩
  · rw [map_bind]
    exact h.bind_evalDistEq fun z hz => (hfg z hz).1
  · rw [mem_support_bind_iff] at hw
    obtain ⟨z, hz, hw⟩ := hw
    exact (hfg z (h.2 z hz)).2 w hw

private theorem Couples.pure {α β : Type} {Φ : β → α} {I : β → Prop} (b : β) (hb : I b) :
    Couples Φ I (pure (Φ b)) (pure b) :=
  ⟨by simp, fun z hz => by
    simp only [MonadAttach.support_pure, Set.mem_singleton_iff] at hz
    exact hz ▸ hb⟩

private theorem Couples.of_eq {α β : Type} {Φ : β → α} {I : β → Prop} {x : ProbComp α}
    {y : ProbComp β} (h : Φ <$> y = x) (hI : ∀ z ∈ support y, I z) : Couples Φ I x y :=
  ⟨h ▸ EvalDistEq.rfl, hI⟩

private theorem Couples.map_right {α β β' : Type} {Φ : β → α} {I : β → Prop} {x : ProbComp α}
    {y : ProbComp β} (h : Couples Φ I x y) {Φ' : β' → α} {I' : β' → Prop} (f : β → β')
    (hΦ : ∀ z, Φ' (f z) = Φ z) (hI : ∀ z, I z → I' (f z)) : Couples Φ' I' x (f <$> y) := by
  refine ⟨?_, fun w hw => ?_⟩
  · rw [Functor.map_map]
    simpa only [hΦ] using h.1
  · rw [support_map] at hw
    obtain ⟨z, hz, rfl⟩ := hw
    exact hI z (h.2 z hz)

private theorem Couples.bind_same {α β γ : Type} {Φ : β → α} {I : β → Prop} (x : ProbComp γ)
    {f : γ → ProbComp α} {g : γ → ProbComp β} (h : ∀ a, Couples Φ I (f a) (g a)) :
    Couples Φ I (x >>= f) (x >>= g) :=
  Couples.bind (Φ := id) (I := fun _ => True) ⟨by simp, fun _ _ => trivial⟩ fun a _ => h a

/-! ### The single-RO cache as a merge of the two-RO caches -/

/-- The single-RO cache represented by the translation cache `c` and the two-RO caches `s`,
with forwarded prefix `p`. An entry `(p, m)` holds `(r, k)` when the coin cache holds `r` and the
key cache holds `k` at `m`; an entry at another prefix is read from `c`. -/
private def mergeCache [DecidableEq PKHash] (p : PKHash) (c : SingleROQueryCache PKHash M R K)
    (s : UTransform.QueryCache M R M K) : SingleROQueryCache PKHash M R K :=
  QueryCache.ofFn fun x : PKHash × M =>
    if x.1 = p then (s.1 x.2).bind fun r => (s.2 x.2).map fun k => (r, k) else c x

/-- The coin cache and the key cache of `s` are defined at the same messages. -/
private def CachesSynced (s : UTransform.QueryCache M R M K) : Prop :=
  ∀ m, (s.1 m).isSome = (s.2 m).isSome

private lemma mergeCache_apply_self [DecidableEq PKHash] (p : PKHash)
    (c : SingleROQueryCache PKHash M R K) (s : UTransform.QueryCache M R M K) (m : M) :
    mergeCache p c s (p, m) = (s.1 m).bind fun r => (s.2 m).map fun k => (r, k) := by
  simp [mergeCache]

private lemma mergeCache_apply_of_ne [DecidableEq PKHash] {p p' : PKHash} (h : p' ≠ p)
    (c : SingleROQueryCache PKHash M R K) (s : UTransform.QueryCache M R M K) (m : M) :
    mergeCache p c s (p', m) = c (p', m) := by
  simp [mergeCache, h]

private lemma mergeCache_cacheQuery_self [DecidableEq PKHash] [DecidableEq M] (p : PKHash)
    (c : SingleROQueryCache PKHash M R K) (s : UTransform.QueryCache M R M K) (m : M) (r : R)
    (k : K) :
    mergeCache p c (s.1.cacheQuery m r, s.2.cacheQuery m k) =
      (mergeCache p c s).cacheQuery (p, m) (r, k) := by
  refine QueryCache.ext fun ⟨p', m'⟩ => ?_
  by_cases hp : p' = p
  · subst hp
    by_cases hm : m' = m
    · subst hm
      simp [mergeCache]
    · have hne : ((p', m') : PKHash × M) ≠ (p', m) := by simp [hm]
      rw [QueryCache.cacheQuery_of_ne _ _ hne]
      simp [mergeCache, QueryCache.cacheQuery_of_ne _ _ hm]
  · have hne : ((p', m') : PKHash × M) ≠ (p, m) := by simp [hp]
    rw [QueryCache.cacheQuery_of_ne _ _ hne]
    simp [mergeCache, hp]

private lemma mergeCache_cacheQuery_of_ne [DecidableEq PKHash] [DecidableEq M] {p p' : PKHash}
    (h : p' ≠ p) (c : SingleROQueryCache PKHash M R K) (s : UTransform.QueryCache M R M K)
    (m : M) (out : R × K) :
    mergeCache p (c.cacheQuery (p', m) out) s = (mergeCache p c s).cacheQuery (p', m) out := by
  refine QueryCache.ext fun ⟨p'', m'⟩ => ?_
  by_cases hp : p'' = p
  · subst hp
    have hne : ((p'', m') : PKHash × M) ≠ (p', m) := by simp [Ne.symm h]
    rw [QueryCache.cacheQuery_of_ne _ _ hne]
    simp [mergeCache]
  · by_cases hx : ((p'', m') : PKHash × M) = (p', m)
    · rw [hx]
      simp [mergeCache, h]
    · rw [QueryCache.cacheQuery_of_ne _ _ hx]
      simp [mergeCache, hp, QueryCache.cacheQuery_of_ne _ _ hx]

private lemma mergeCache_empty [DecidableEq PKHash] (p : PKHash) :
    mergeCache (M := M) (R := R) (K := K) p ∅ (∅, ∅) = ∅ :=
  QueryCache.ext fun x => by simp [mergeCache]

private lemma cachesSynced_empty : CachesSynced (M := M) (R := R) (K := K) (∅, ∅) :=
  fun _ => rfl

private lemma CachesSynced.cacheQuery [DecidableEq M] {s : UTransform.QueryCache M R M K}
    (hs : CachesSynced s) (m : M) (r : R) (k : K) :
    CachesSynced (s.1.cacheQuery m r, s.2.cacheQuery m k) := by
  intro (m' : M)
  by_cases hm : m' = m
  · subst hm
    simp
  · simp only [QueryCache.cacheQuery_of_ne _ _ hm]
    exact hs m'

/-! ### Coupling the single-RO world with the eager two-RO world -/

section coupling

variable [DecidableEq PKHash] [DecidableEq M] [SampleableType R] [SampleableType K]

/-- The query handler of `singleRORuntime`: uniform queries are sampled, and hash queries use the
lazy single-RO cache. -/
private noncomputable abbrev singleROWorldImpl :
    QueryImpl (singleROOracleSpec PKHash M R K)
      (StateT (SingleROQueryCache PKHash M R K) ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT (SingleROQueryCache PKHash M R K) ProbComp) +
    singleROOracleImpl (PKHash := PKHash) (M := M) (R := R) (K := K)

private lemma singleROOracleImpl_run (x : PKHash × M) (c : SingleROQueryCache PKHash M R K) :
    (singleROOracleImpl x).run c = (match c x with
      | some out => pure (out, c)
      | none => do
          let r ← ($ᵗ R : ProbComp R)
          let k ← ($ᵗ K : ProbComp K)
          pure ((r, k), c.cacheQuery x (r, k))) := by
  rcases hc : c x with _ | out <;> simp [hc]

private lemma singleROWorldImpl_hash (x : PKHash × M) :
    simulateQ (singleROWorldImpl (PKHash := PKHash) (M := M) (R := R) (K := K))
      (liftM ((singleROHashOracleSpec PKHash M R K).query x) :
        OracleComp (singleROOracleSpec PKHash M R K) (R × K)) = singleROOracleImpl x := by
  rw [show (liftM ((singleROHashOracleSpec PKHash M R K).query x) :
    OracleComp (singleROOracleSpec PKHash M R K) (R × K)) =
      liftM ((singleROOracleSpec PKHash M R K).query (.inr x)) from rfl]
  simp only [simulateQ_spec_query, QueryImpl.add_apply_inr]

/-- A `ProbComp` computation keeps the related states of the two worlds related. -/
private theorem Couples.liftM (p : PKHash) {α : Type} (pc : ProbComp α)
    (c : SingleROQueryCache PKHash M R K) (s : UTransform.QueryCache M R M K)
    (hs : CachesSynced s) :
    Couples (fun z : α × UTransform.QueryCache M R M K => (z.1, mergeCache p c z.2))
      (fun z => CachesSynced z.2)
      ((simulateQ singleROWorldImpl (liftM pc :
        OracleComp (singleROOracleSpec PKHash M R K) α)).run (mergeCache p c s))
      ((simulateQ twoROEagerImpl (liftM pc : OracleComp (TwoROSpec M R K) α)).run s) := by
  refine Couples.of_eq ?_ ?_
  · simp [withStateOracle_liftM_run]
  · simp only [withStateOracle_liftM_run, MonadAttach.support_map, Set.mem_image,
      MonadAttach.mem_support, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    exact fun _ _ => hs

/-- A single-RO hash query at the forwarded prefix and its translation into a coin query and a key
query of the eager two-RO world are related along `mergeCache`. -/
private theorem hashStep_couples_self (p : PKHash)
    (dec₁ : C → OracleComp (singleROOracleSpec PKHash M R K) (Option K))
    (dec₂ : C → OracleComp (TwoROSpec M R K) (Option K)) (m : M)
    (c : SingleROQueryCache PKHash M R K) (s : UTransform.QueryCache M R M K)
    (hs : CachesSynced s) :
    Couples (fun z : ((R × K) × SingleROQueryCache PKHash M R K) ×
        UTransform.QueryCache M R M K => (z.1.1, mergeCache p z.1.2 z.2))
      (fun z => CachesSynced z.2)
      ((simulateQ singleROWorldImpl ((QueryImpl.id' (singleROOracleSpec PKHash M R K) +
        QueryImpl.mk dec₁) (.inl (.inr (p, m))))).run (mergeCache p c s))
      ((simulateQ twoROEagerImpl (simulateQ (QueryImpl.id' (TwoROSpec M R K) + QueryImpl.mk dec₂)
        ((singleToTwoImpl (M := M) (R := R) (K := K) (C := C)
          (m := OracleComp (TwoROSpec M R K + (C →ₒ Option K))) p
          (.inl (.inr (p, m)))).run c))).run s) := by
  simp only [singleToTwoImpl, singleToTwoHash, QueryImpl.add_apply_eq, QueryImpl.add_apply_inl,
    QueryImpl.add_apply_inr]
  simp only [add_apply_inl, add_apply_inr, QueryImpl.id'_apply, simulateQ_query,
    OracleQuery.input_query, OracleQuery.cont_query, QueryImpl.add_apply_inr,
    singleROOracleImpl_apply, bind_pure_comp, map_bind, id_map, StateT.run_bind, StateT.run_get,
    pure_bind, ↓reduceIte, HasQuery.instOfMonadLift_query, StateT.run_monadLift, monadLift_self,
    StateT.run_map, Functor.map_map, bind_map_left, simulateQ_bind, simulateQ_map,
    twoROEagerImpl_coin_query, QueryImpl.add_apply_inl, eagerCoinOracleImpl_apply,
    twoROEagerImpl_key_query, UTransform.keyOracleImpl_apply, bind_assoc]
  have hsm := hs m
  rcases hc : s.1 m with _ | r <;> rcases hk : s.2 m with _ | k <;> simp only [hc, hk] at hsm <;>
    simp at hsm
  · refine Couples.of_eq ?_ ?_
    · simp [mergeCache_apply_self, hc, hk, mergeCache_cacheQuery_self]
    · simpa using fun a b => hs.cacheQuery m a b
  · refine Couples.of_eq ?_ ?_
    · simp [mergeCache_apply_self, hc, hk]
    · simpa [hk] using hs

/-- A single-RO hash query at a prefix other than the forwarded one reads the translation cache
in the two-RO world and leaves the two-RO caches unchanged. -/
private theorem hashStep_couples_of_ne {p p' : PKHash} (hp : p' ≠ p)
    (dec₁ : C → OracleComp (singleROOracleSpec PKHash M R K) (Option K))
    (dec₂ : C → OracleComp (TwoROSpec M R K) (Option K)) (m : M)
    (c : SingleROQueryCache PKHash M R K) (s : UTransform.QueryCache M R M K)
    (hs : CachesSynced s) :
    Couples (fun z : ((R × K) × SingleROQueryCache PKHash M R K) ×
        UTransform.QueryCache M R M K => (z.1.1, mergeCache p z.1.2 z.2))
      (fun z => CachesSynced z.2)
      ((simulateQ singleROWorldImpl ((QueryImpl.id' (singleROOracleSpec PKHash M R K) +
        QueryImpl.mk dec₁) (.inl (.inr (p', m))))).run (mergeCache p c s))
      ((simulateQ twoROEagerImpl (simulateQ (QueryImpl.id' (TwoROSpec M R K) + QueryImpl.mk dec₂)
        ((singleToTwoImpl (M := M) (R := R) (K := K) (C := C)
          (m := OracleComp (TwoROSpec M R K + (C →ₒ Option K))) p
          (.inl (.inr (p', m)))).run c))).run s) := by
  simp only [singleToTwoImpl, singleToTwoHash, QueryImpl.add_apply_eq, QueryImpl.add_apply_inl,
    QueryImpl.add_apply_inr]
  simp only [hp, ite_false]
  rcases hc : c (p', m) with _ | out
  · refine Couples.of_eq ?_ ?_
    · simp [hc, mergeCache_apply_of_ne hp, twoROEagerImpl_liftM_run,
        mergeCache_cacheQuery_of_ne hp]
    · simp only [add_apply_inl, add_apply_inr, bind_pure_comp, StateT.run_bind, StateT.run_get,
        pure_bind, hc, StateT.run_monadLift, monadLift_self, StateT.run_map, StateT.run_set,
        map_pure, Functor.map_map, bind_map_left, simulateQ_bind, simulateQ_map,
        twoROEagerImpl_liftM_run, MonadAttach.support_bind, support_uniformSample, Set.mem_univ,
        MonadAttach.support_map, Set.image_univ, Set.iUnion_true, Set.mem_iUnion, Set.mem_range,
        forall_exists_index, Prod.forall, Prod.mk.injEq, and_imp, forall_eq_apply_imp_iff,
        forall_eq]
      rintro _ _ _ _ _ - rfl
      exact hs
  · refine Couples.of_eq ?_ ?_
    · simp [hc, mergeCache_apply_of_ne hp]
    · simpa [hc] using hs

/-- **One adversary phase.** Let the single-RO and the two-RO decapsulation oracles `dec₁` and
`dec₂` be related along `mergeCache` for every ciphertext, and start from related synchronized
states. Run an adversary phase with `dec₁` in the single-RO world, and its translation through
`singleToTwoImpl p` with `dec₂` in the eager two-RO world. Then the two runs are related along
`mergeCache p`. -/
private theorem phase_couples (p : PKHash)
    (dec₁ : C → OracleComp (singleROOracleSpec PKHash M R K) (Option K))
    (dec₂ : C → OracleComp (TwoROSpec M R K) (Option K))
    (hdec : ∀ (x : C) (c : SingleROQueryCache PKHash M R K) (s : UTransform.QueryCache M R M K),
      CachesSynced s → Couples (fun z : Option K × UTransform.QueryCache M R M K =>
        (z.1, mergeCache p c z.2)) (fun z => CachesSynced z.2)
        ((simulateQ singleROWorldImpl (dec₁ x)).run (mergeCache p c s))
        ((simulateQ twoROEagerImpl (dec₂ x)).run s))
    {α : Type} (A : OracleComp (singleROOracleSpec PKHash M R K + (C →ₒ Option K)) α)
    (c : SingleROQueryCache PKHash M R K) (s : UTransform.QueryCache M R M K)
    (hs : CachesSynced s) :
    Couples (fun z : (α × SingleROQueryCache PKHash M R K) × UTransform.QueryCache M R M K =>
        (z.1.1, mergeCache p z.1.2 z.2)) (fun z => CachesSynced z.2)
      ((simulateQ singleROWorldImpl (simulateQ
        (QueryImpl.id' (singleROOracleSpec PKHash M R K) + QueryImpl.mk dec₁) A)).run
          (mergeCache p c s))
      ((simulateQ twoROEagerImpl (simulateQ (QueryImpl.id' (TwoROSpec M R K) + QueryImpl.mk dec₂)
        ((simulateQ (singleToTwoImpl (M := M) (R := R) (K := K) (C := C)
          (m := OracleComp (TwoROSpec M R K + (C →ₒ Option K))) p) A).run c))).run s) := by
  induction A using OracleComp.inductionOn generalizing c s with
  | pure a =>
    simpa using Couples.pure (Φ := fun z : (α × SingleROQueryCache PKHash M R K) ×
        UTransform.QueryCache M R M K => (z.1.1, mergeCache p z.1.2 z.2))
      (I := fun z => CachesSynced z.2) ((a, c), s) hs
  | query_bind t next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    refine Couples.bind (Φ := fun z : (_ × SingleROQueryCache PKHash M R K) ×
        UTransform.QueryCache M R M K => (z.1.1, mergeCache p z.1.2 z.2))
      (I := fun z => CachesSynced z.2) ?_ fun z hz => ih z.1.1 z.1.2 z.2 hz
    rcases t with (n | ⟨p', m⟩) | x
    · refine Couples.of_eq ?_ ?_
      · simp [singleToTwoImpl, QueryImpl.add_apply_eq, twoROEagerImpl_liftM_run]
      · simpa [singleToTwoImpl, QueryImpl.add_apply_eq, twoROEagerImpl_liftM_run] using hs
    · by_cases hp : p' = p
      · subst hp
        exact hashStep_couples_self p' dec₁ dec₂ m c s hs
      · exact hashStep_couples_of_ne hp dec₁ dec₂ m c s hs
    · simp only [singleToTwoImpl, QueryImpl.add_apply_eq, QueryImpl.add_apply_inr]
      simp only [add_apply_inr, HasQuery.instOfMonadLift_query, StateT.run_monadLift,
        monadLift_self, bind_pure_comp, simulateQ_map, StateT.run_map]
      rw [decQuery_simulateQ]
      exact (hdec x c s hs).map_right _ (fun _ => rfl) (fun _ h => h)

/-- Decapsulation of the single-RO scheme and of the two-RO scheme are related along
`mergeCache (pkh pk)`, from related synchronized states. -/
private theorem decaps_couples [DecidableEq C] [SampleableType M]
    (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C) (pkh : PK → PKHash)
    (policy : RejectionPolicy K C) (pk : PK) (sk : SK) (fb : policy.FallbackState) (x : C)
    (c : SingleROQueryCache PKHash M R K) (s : UTransform.QueryCache M R M K)
    (hs : CachesSynced s) :
    Couples (fun z : Option K × UTransform.QueryCache M R M K =>
        (z.1, mergeCache (pkh pk) c z.2)) (fun z => CachesSynced z.2)
      ((simulateQ singleROWorldImpl ((singleRO (M := M) (C := C) (R := R) (K := K) pke pkh
        policy).decaps ((pk, sk), fb) x)).run (mergeCache (pkh pk) c s))
      ((simulateQ twoROEagerImpl ((UTransform (m := OracleComp (TwoROSpec M R K)) pke
        (fun m _ => m) policy).decaps ((pk, sk), fb) x)).run s) := by
  simp only [singleRO, UTransform, scheme, singleROVariant, UTransform.variant]
  rcases hd : pke.decrypt sk x with _ | msg
  · refine Couples.of_eq ?_ ?_
    · simp
    · simpa using hs
  · simp only [HasQuery.instOfMonadLift_query, simulateQ_bind, StateT.run_bind,
      singleROWorldImpl_hash, twoROEagerImpl_hash_coin, bind_assoc, pure_bind]
    rw [singleROOracleImpl_run, twoROEagerImpl_run_coin, mergeCache_apply_self]
    have hsm := hs msg
    rcases hc : s.1 msg with _ | r <;> rcases hk : s.2 msg with _ | k <;>
      simp only [hc, hk] at hsm <;> simp at hsm
    · refine Couples.of_eq ?_ ?_
      · simp only [add_apply_inr, add_apply_inl, bind_pure_comp, simulateQ_ite, simulateQ_map,
          simulateQ_pure, bind_assoc, bind_map_left, map_bind, Option.map_none,
          Option.bind_fun_none]
        congr 1
        funext r
        congr 1
        funext k
        rw [← mergeCache_cacheQuery_self]
        by_cases he : pke.encrypt pk msg r = x
        · simp [he, twoROEagerImpl_hash_key, singleROWorldImpl_hash, mergeCache_apply_self]
        · simp [he]
      · simp only [add_apply_inr, add_apply_inl, bind_pure_comp, simulateQ_ite, simulateQ_map,
          simulateQ_pure, bind_assoc, bind_map_left, MonadAttach.support_bind,
          support_uniformSample, Set.mem_univ, Set.iUnion_true, Set.mem_iUnion,
          MonadAttach.mem_support, forall_exists_index, Prod.forall]
        intro a a₁ b r k hz
        by_cases he : pke.encrypt pk msg r = x
        · simp only [he, ↓reduceIte, twoROEagerImpl_hash_key, QueryImpl.add_apply_inr,
            UTransform.keyOracleImpl_apply, bind_pure_comp, map_bind, StateT.run_bind,
            StateT.run_get, StateT.run_map, pure_bind, QueryCache.cacheQuery_self,
            StateT.run_pure, map_pure, MonadAttach.canReturn_pure_iff, Prod.mk.injEq] at hz
          obtain ⟨-, rfl, rfl⟩ := hz
          exact hs.cacheQuery msg r k
        · simp only [he, ↓reduceIte, StateT.run_pure, MonadAttach.canReturn_pure_iff,
            Prod.mk.injEq] at hz
          obtain ⟨-, rfl, rfl⟩ := hz
          exact hs.cacheQuery msg r k
    · refine Couples.of_eq ?_ ?_
      · by_cases he : pke.encrypt pk msg r = x
        · simp [he, singleROWorldImpl_hash, twoROEagerImpl_hash_key, hc, hk,
            mergeCache_apply_self]
        · simp [he]
      · by_cases he : pke.encrypt pk msg r = x <;>
          simpa [he, twoROEagerImpl_hash_key, hk] using hs

/-- The post-challenge decapsulation oracles of the two schemes, which refuse the challenge
ciphertext `cStar`, are related along `mergeCache (pkh pk)`. -/
private theorem postDecaps_couples [DecidableEq C] [SampleableType M]
    (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C) (pkh : PK → PKHash)
    (policy : RejectionPolicy K C) (pk : PK) (sk : SK) (fb : policy.FallbackState)
    (cStar x : C) (c : SingleROQueryCache PKHash M R K) (s : UTransform.QueryCache M R M K)
    (hs : CachesSynced s) :
    Couples (fun z : Option K × UTransform.QueryCache M R M K =>
        (z.1, mergeCache (pkh pk) c z.2)) (fun z => CachesSynced z.2)
      ((simulateQ singleROWorldImpl (if x = cStar then
          (pure none : OracleComp (singleROOracleSpec PKHash M R K) (Option K)) else
          (singleRO (M := M) (C := C) (R := R) (K := K) pke pkh policy).decaps
            ((pk, sk), fb) x)).run (mergeCache (pkh pk) c s))
      ((simulateQ twoROEagerImpl (if x = cStar then
          (pure none : OracleComp (TwoROSpec M R K) (Option K)) else
          (UTransform (m := OracleComp (TwoROSpec M R K)) pke (fun m _ => m) policy).decaps
            ((pk, sk), fb) x)).run s) := by
  split_ifs
  · exact Couples.of_eq (by simp) (by simpa using hs)
  · exact decaps_couples pke pkh policy pk sk fb x c s hs

/-- Encapsulation of the single-RO scheme and of the two-RO scheme are related along
`mergeCache (pkh pk)`, from related synchronized states. -/
private theorem encaps_couples [DecidableEq C] [SampleableType M]
    (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C) (pkh : PK → PKHash)
    (policy : RejectionPolicy K C) (pk : PK) (c : SingleROQueryCache PKHash M R K)
    (s : UTransform.QueryCache M R M K) (hs : CachesSynced s) :
    Couples (fun z : (C × K) × UTransform.QueryCache M R M K =>
        (z.1, mergeCache (pkh pk) c z.2)) (fun z => CachesSynced z.2)
      ((simulateQ singleROWorldImpl ((singleRO (M := M) (C := C) (R := R) (K := K) pke pkh
        policy).encaps pk)).run (mergeCache (pkh pk) c s))
      ((simulateQ twoROEagerImpl ((UTransform (m := OracleComp (TwoROSpec M R K)) pke
        (fun m _ => m) policy).encaps pk)).run s) := by
  simp only [singleRO, UTransform, scheme, singleROVariant, UTransform.variant,
    HasQuery.instOfMonadLift_query, simulateQ_bind, StateT.run_bind, singleROWorldImpl_hash,
    twoROEagerImpl_hash_coin, twoROEagerImpl_hash_key, bind_assoc, pure_bind]
  simp only [withStateOracle_liftM_run, bind_map_left]
  refine Couples.bind_same _ fun msg => ?_
  have hsm := hs msg
  rw [singleROOracleImpl_run, twoROEagerImpl_run_coin, mergeCache_apply_self]
  rcases hc : s.1 msg with _ | r <;> rcases hk : s.2 msg with _ | k <;>
    simp only [hc, hk] at hsm <;> simp at hsm
  · refine Couples.of_eq ?_ ?_
    · simp [mergeCache_cacheQuery_self]
    · simp only [add_apply_inr, add_apply_inl, bind_pure_comp, QueryImpl.add_apply_inr,
        UTransform.keyOracleImpl_apply, StateT.run_bind, StateT.run_get, pure_bind,
        simulateQ_pure, StateT.run_pure, bind_assoc, bind_map_left, QueryCache.cacheQuery_self,
        map_pure, MonadAttach.support_bind, support_uniformSample, Set.mem_univ,
        MonadAttach.support_map, Set.image_univ, Set.iUnion_true, Set.mem_iUnion, Set.mem_range,
        forall_exists_index, Prod.forall, Prod.mk.injEq, and_imp, forall_eq_apply_imp_iff]
      rintro _ k _ _ r - rfl rfl
      exact hs.cacheQuery msg r k
  · refine Couples.of_eq ?_ ?_
    · simp [mergeCache_apply_self, hc, hk]
    · simpa [hk] using hs

omit [DecidableEq PKHash] [DecidableEq M] [SampleableType R] [SampleableType K] in
private lemma preChallengeImpl_singleRO [DecidableEq PKHash] [DecidableEq M] [DecidableEq C]
    [SampleableType M] [SampleableType R] [SampleableType K]
    (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C) (pkh : PK → PKHash)
    (policy : RejectionPolicy K C) (sk : (PK × SK) × policy.FallbackState) :
    (singleRO (M := M) (C := C) (R := R) (K := K) pke pkh policy).IND_CCA_preChallengeImpl sk =
      QueryImpl.id' (singleROOracleSpec PKHash M R K) +
        QueryImpl.mk ((singleRO pke pkh policy).decaps sk) := rfl

private lemma preChallengeImpl_twoRO [DecidableEq C] [SampleableType M]
    (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C) (policy : RejectionPolicy K C)
    (sk : (PK × SK) × policy.FallbackState) :
    (UTransform (m := OracleComp (TwoROSpec M R K)) pke (fun m _ => m)
      policy).IND_CCA_preChallengeImpl sk =
      QueryImpl.id' (TwoROSpec M R K) + QueryImpl.mk
        ((UTransform (m := OracleComp (TwoROSpec M R K)) pke (fun m _ => m) policy).decaps sk) :=
  rfl

private lemma postChallengeImpl_singleRO [DecidableEq C] [SampleableType M]
    (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C) (pkh : PK → PKHash)
    (policy : RejectionPolicy K C) (sk : (PK × SK) × policy.FallbackState) (cStar : C) :
    (singleRO (M := M) (C := C) (R := R) (K := K) pke pkh policy).IND_CCA_postChallengeImpl sk
      cStar = QueryImpl.id' (singleROOracleSpec PKHash M R K) +
        QueryImpl.mk (spec := C →ₒ Option K) fun c =>
          if c = cStar then (pure none : OracleComp (singleROOracleSpec PKHash M R K) (Option K))
          else (singleRO pke pkh policy).decaps sk c := rfl

private lemma postChallengeImpl_twoRO [DecidableEq C] [SampleableType M]
    (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C) (policy : RejectionPolicy K C)
    (sk : (PK × SK) × policy.FallbackState) (cStar : C) :
    (UTransform (m := OracleComp (TwoROSpec M R K)) pke (fun m _ => m)
      policy).IND_CCA_postChallengeImpl sk cStar =
      QueryImpl.id' (TwoROSpec M R K) + QueryImpl.mk (spec := C →ₒ Option K) fun c =>
        if c = cStar then (pure none : OracleComp (TwoROSpec M R K) (Option K)) else
          (UTransform (m := OracleComp (TwoROSpec M R K)) pke (fun m _ => m) policy).decaps sk c :=
  rfl

private lemma liftProbComp_twoRO {α : Type} (pc : ProbComp α) :
    (UTransform.runtime (M := M) (R := R) (KD := M) (K := K)).liftProbComp.toFun α pc =
      liftM pc := rfl

private lemma liftProbComp_singleRO {α : Type} (pc : ProbComp α) :
    (singleRORuntime (PKHash := PKHash) (M := M) (R := R) (K := K)).liftProbComp.toFun α pc =
      liftM pc := rfl

/-- **Game coupling.** The IND-CCA game of the translated adversary in the eager two-RO world has
the output distribution of the single-RO IND-CCA game. The proof relates the two games stage by
stage along `mergeCache`: key generation, the pre-challenge phase (`phase_couples`), the
challenge bit, encapsulation (`encaps_couples`), the random key, and the post-challenge phase. -/
private theorem game_evalDistEq [DecidableEq C] [SampleableType M]
    (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C) (pkh : PK → PKHash)
    (policy : RejectionPolicy K C)
    (adv : (singleRO (M := M) (C := C) (R := R) (K := K) pke pkh policy).IND_CCA_Adversary) :
    Prod.fst <$> (simulateQ twoROEagerImpl (KEMScheme.IND_CCA_Game UTransform.runtime
      (singleToTwoRO pke pkh policy adv))).run (∅, ∅) =ᵈ
    Prod.fst <$> (simulateQ singleROWorldImpl
      (KEMScheme.IND_CCA_Game singleRORuntime adv)).run ∅ := by
  simp only [KEMScheme.IND_CCA_Game, singleToTwoRO, simulateQ_bind, StateT.run_bind, map_bind]
  refine Couples.bind_evalDistEq (Φ := fun z : (PK × (PK × SK) × policy.FallbackState) ×
      UTransform.QueryCache M R M K => (z.1, mergeCache (pkh z.1.1) ∅ z.2))
    (I := fun z => CachesSynced z.2 ∧ z.1.2.1.1 = z.1.1) ?_ fun z hz => ?_
  · refine Couples.of_eq ?_ ?_
    · simp [singleRO, UTransform, scheme, withStateOracle_liftM_run, mergeCache_empty]
    · simp only [UTransform, scheme, Prod.mk.eta, bind_pure_comp, simulateQ_bind, simulateQ_map,
        StateT.run_bind, withStateOracle_liftM_run, StateT.run_map, Functor.map_map,
        bind_map_left, MonadAttach.support_bind, MonadAttach.mem_support, MonadAttach.support_map,
        Set.mem_iUnion, Set.mem_image, exists_prop, Prod.exists, forall_exists_index, and_imp,
        Prod.forall, Prod.mk.injEq]
      intros
      subst_vars
      exact ⟨cachesSynced_empty, rfl⟩
  · obtain ⟨⟨pk, ⟨⟨pk', sk⟩, fb⟩⟩, s⟩ := z
    obtain ⟨hs, h⟩ := hz
    dsimp only at hs h ⊢
    subst h
    erw [simulateQ_bind]
    simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure, bind_assoc,
      pure_bind]
    rw [preChallengeImpl_singleRO, preChallengeImpl_twoRO]
    refine Couples.bind_evalDistEq (phase_couples (pkh pk') _ _
      (fun x c s hs => decaps_couples pke pkh policy pk' sk fb x c s hs)
      (adv.preChallenge pk') ∅ s hs) fun w hw => ?_
    simp only [liftProbComp_singleRO, liftProbComp_twoRO]
    refine Couples.bind_evalDistEq (Couples.liftM (pkh pk') ($ᵗ Bool) w.1.2 w.2 hw)
      fun v hv => ?_
    refine Couples.bind_evalDistEq (encaps_couples pke pkh policy pk' w.1.2 v.2 hv)
      fun e he => ?_
    refine Couples.bind_evalDistEq (Couples.liftM (pkh pk') ($ᵗ K) w.1.2 e.2 he)
      fun u hu => ?_
    erw [simulateQ_bind]
    simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure, bind_assoc,
      pure_bind]
    rw [postChallengeImpl_singleRO, postChallengeImpl_twoRO]
    refine Couples.bind_evalDistEq (phase_couples (pkh pk') _ _
      (fun x c s hs => postDecaps_couples pke pkh policy pk' sk fb e.1.1 x c s hs)
      _ w.1.2 u.2 hu) fun t ht => ?_
    simp

end coupling

/-- For the identity key-derivation input, the single-RO IND-CCA advantage equals the two-RO
IND-CCA advantage of the translated adversary `singleToTwoRO pkh adv`. -/
theorem singleRO_IND_CCA_Advantage_eq
    (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C)
    (pkh : PK → PKHash) (policy : RejectionPolicy K C)
    [DecidableEq PKHash] [DecidableEq M] [DecidableEq C]
    [SampleableType M] [SampleableType R] [SampleableType K]
    (adv : (singleRO (M := M) (C := C) (R := R) (K := K) pke pkh policy).IND_CCA_Adversary) :
    KEMScheme.IND_CCA_Advantage (singleRORuntime (PKHash := PKHash)) adv =
      KEMScheme.IND_CCA_Advantage
        (UTransform.runtime (R := R) (KD := M) (K := K)) (singleToTwoRO pke pkh policy adv) := by
  unfold KEMScheme.IND_CCA_Advantage
  congr 1
  rw [singleRORuntime, UTransform.runtime, ProbCompRuntime.withStateOracle_evalDist,
    ProbCompRuntime.withStateOracle_evalDist]
  simp only [StateT.run'_eq]
  exact ((game_evalDistEq pke pkh policy adv).symm.trans
    (twoROEagerImpl_evalDistEq_twoROLazyImpl _ _)).evalDist_eq

end FujisakiOkamoto
