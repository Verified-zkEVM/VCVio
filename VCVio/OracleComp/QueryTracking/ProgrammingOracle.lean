/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import VCVio.OracleComp.QueryTracking.CachingOracle
public import VCVio.OracleComp.SimSemantics.StateT.StateProjection

/-!
# Programmable Oracles

This file defines handler transformers that **program** an oracle: they answer chosen inputs with
chosen values instead of asking the underlying handler. A programming policy
`policy : OracleSpec.ProgrammingPolicy spec` gives an optional answer for each input. The handler
`so.withProgramming policy` caches answers like `so.withCaching` and keeps a flag that records
whether a programmed answer was ever used. In an identical-until-bad argument this flag is the
bad event: the programmed run and the cached run behave the same until it is set.

`so.withProgramming policy` acts on any handler `so : QueryImpl spec m` and threads the state
`(cache, bad) : spec.QueryCache × Bool` in a `StateT` layer over `m`. On a query `t` it returns the
cached answer if `t` is cached. On a miss with `policy t = some v` it caches `v`, sets the flag
and returns `v`. On a miss with `policy t = none` it calls `so t`, caches the answer and returns
it. Run it as `(simulateQ (so.withProgramming policy) oa).run (∅, false)`.

## Main definitions

* `OracleSpec.ProgrammingPolicy spec`: an optional programmed answer for each input.
* `OracleSpec.ProgrammingPolicy.empty`: the policy that programs no input.
* `QueryImpl.withRedirect so redirect`: the handler `redirect`, written so that a game hop names
  both the original handler `so` and its substitute.
* `QueryImpl.withProgramming so policy`: caches answers, answers a new query from `policy` when it
  programs that input and from `so` otherwise, and sets a flag when it uses `policy`.
* `QueryImpl.withCachingTrackingPolicy so policy`: `so.withCaching` with the same flag, set when a
  new query hits a programmed input, but answered by `so` as if unprogrammed.

## Main statements

* `QueryImpl.withProgramming_bad_monotone`: once the flag is set, every query keeps it set.
* `OracleComp.ProgramLogic.Relational.withProgramming_empty_run_proj_eq`: with the empty policy,
  discarding the flag from a `withProgramming` run gives the `withCaching` run.
* `OracleComp.ProgramLogic.Relational.withCachingTrackingPolicy_run_proj_eq'`: for every policy,
  discarding the flag from a `withCachingTrackingPolicy` run gives the `withCaching` run.
* `OracleComp.ProgramLogic.Relational.isTotalQueryBound_run_simulateQ_withProgramming`, with the
  `IsQueryBoundP` and `IsPerIndexQueryBound` versions and the versions for
  `withCachingTrackingPolicy`: a query bound on `oa` carries over to the run when each `so t` makes
  at most one query, with the matching conditions on `so` for the other two kinds of bound.

## Implementation notes

The cache in the state of `withProgramming` makes answers consistent: a repeated query of a
programmed input returns the same value. An adversary therefore cannot detect programming by
repeating queries. Only a cache miss at a programmed input sets the flag.

`withCachingTrackingPolicy` sets the flag under the same condition as `withProgramming` but does
not program: it calls `so t` and caches the answer. At each step from a state whose flag is unset,
the two handlers either give the same distribution of answer, cache and flag (a cache hit, or a
miss at an unprogrammed input), or both set the flag, possibly with different answers and caches.
This is the step condition of the identical-until-bad bound
`measureETVDist_withProgramming_withCachingTrackingPolicy_run_le_prEvent_bad` in
`VCVio/ProgramLogic/Relational/ProgrammingOracle.lean`. Since discarding its flag gives the
`withCaching` run, the theorem `measureETVDist_simulateQ_withCaching_withProgramming_le_prEvent_bad`
in the same file bounds the total variation distance between the output distributions of
`withCaching` and `withProgramming policy` by the probability that the programmed run, started
from the same cache with the flag unset, ends with the flag set. The theorems
`OracleComp.ProgramLogic.Relational.programming_collision_bound` and
`OracleComp.ProgramLogic.Relational.programming_collision_bound_qP_qH_β` take a bound on this
probability as a hypothesis. These theorems, and the theorems about runs in this file, are in the
namespace `OracleComp.ProgramLogic.Relational`.
-/

@[expose] public section

universe u v

open OracleComp OracleSpec

variable {ι : Type u} {spec : OracleSpec ι}

namespace OracleSpec

/-- A programming policy: an optional programmed answer for each oracle input.

On a cache miss at `t`, `withProgramming` returns `v` if `policy t = some v` and
queries the underlying handler if `policy t = none`. -/
def ProgrammingPolicy (spec : OracleSpec ι) : Type _ :=
  (t : spec.Domain) → Option (spec.Range t)

namespace ProgrammingPolicy

instance : Inhabited (ProgrammingPolicy spec) := ⟨fun _ => none⟩

/-- The empty programming policy: no input is programmed. With this policy, discarding the flag
of a `withProgramming` run gives the `withCaching` run (`withProgramming_empty_run_proj_eq`). -/
@[reducible] def empty : ProgrammingPolicy spec := fun _ => none

@[simp] lemma empty_apply (t : spec.Domain) :
    (empty : ProgrammingPolicy spec) t = none := rfl

end ProgrammingPolicy

end OracleSpec

namespace QueryImpl

variable {m : Type u → Type v}

/-! ## Redirect -/

/-- Replace the oracle that answers an adversary's queries in a game hop. For example, changing
`simulateQ so adv` to `simulateQ (so.withRedirect (fun t => pure (table t))) adv` runs the same
adversary against a fixed table. Writing the hop this way names both the original oracle and its
replacement. Since `so.withRedirect redirect` is definitionally `redirect`, the callback must
call `so t` explicitly to forward a query `t` to the original oracle. -/
def withRedirect (_so : QueryImpl spec m)
    (redirect : (t : spec.Domain) → m (spec.Range t)) :
    QueryImpl spec m :=
  ⟨redirect⟩

@[simp] lemma withRedirect_apply (so : QueryImpl spec m)
    (redirect : (t : spec.Domain) → m (spec.Range t)) (t : spec.Domain) :
    so.withRedirect redirect t = redirect t := rfl

variable [DecidableEq ι] [Monad m]

/-! ## Programming -/

/-- Program the handler `so` with `policy`. The handler keeps a cache and a flag, in the state
`StateT (spec.QueryCache × Bool) m`. On a query `t`:

* if `t` is cached, it returns the cached answer (repeated queries get the same answer);
* if `t` is not cached and `policy t = some v`, it caches `v`, sets the flag and returns `v`;
* if `t` is not cached and `policy t = none`, it calls `so t`, caches the answer and returns it,
  leaving the flag unchanged.

Run it as `(simulateQ (so.withProgramming policy) oa).run (∅, false)`. The flag is the bad event
of an identical-until-bad argument. For `ProgrammingPolicy.empty`, discarding the flag gives the
output and final cache of `withCaching` (`withProgramming_empty_run_proj_eq`). -/
def withProgramming
    (so : QueryImpl spec m) (policy : ProgrammingPolicy spec) :
    QueryImpl spec (StateT (spec.QueryCache × Bool) m) :=
  withCachingAux
    (fun _ _ _ bad => bad)
    (fun (t : spec.Domain) (_ : spec.QueryCache) (bad : Bool) =>
      match policy t with
      | some v => (pure (v, true) : m (spec.Range t × Bool))
      | none => (fun u => (u, bad)) <$> so t)

@[simp] lemma withProgramming_apply (so : QueryImpl spec m) (policy : ProgrammingPolicy spec)
    (t : spec.Domain) :
    so.withProgramming policy t =
      StateT.mk fun s => match s.1 t with
      | some v => pure (v, s)
      | none =>
          (fun p : spec.Range t × Bool => (p.1, (s.1.cacheQuery t p.1, p.2))) <$>
            (match policy t with
            | some v => pure (v, true)
            | none => (fun u => (u, s.2)) <$> so t) := rfl

/-! ## Tracker partner of `withProgramming` -/

/-- `so.withCaching` with the flag of `withProgramming` added: the state is
`StateT (spec.QueryCache × Bool) m`, and a cache miss at an input `t` with `policy t ≠ none` sets
the flag, as in `withProgramming`. The handler does not program: on every miss it calls `so t` and
caches the answer.

It is the identical-until-bad partner of `withProgramming`. At each step the two handlers either
give the same distribution of answer, cache and flag (a cache hit, or a miss at an unprogrammed
input), or both set the flag, possibly with different answers and caches. This is the step
condition of `measureETVDist_withProgramming_withCachingTrackingPolicy_run_le_prEvent_bad`. -/
def withCachingTrackingPolicy
    (so : QueryImpl spec m) (policy : ProgrammingPolicy spec) :
    QueryImpl spec (StateT (spec.QueryCache × Bool) m) :=
  withCachingAux
    (fun _ _ _ bad => bad)
    (fun (t : spec.Domain) (_ : spec.QueryCache) (bad : Bool) =>
      (fun u => (u, if (policy t).isSome then true else bad)) <$> so t)

@[simp] lemma withCachingTrackingPolicy_apply
    (so : QueryImpl spec m) (policy : ProgrammingPolicy spec) (t : spec.Domain) :
    so.withCachingTrackingPolicy policy t =
      StateT.mk fun s => match s.1 t with
      | some v => pure (v, s)
      | none =>
          (fun p : spec.Range t × Bool => (p.1, (s.1.cacheQuery t p.1, p.2))) <$>
            ((fun u => (u, if (policy t).isSome then true else s.2)) <$> so t) := rfl

/-! ## Bad-flag monotonicity -/

variable [LawfulMonad m] [MonadAttach m] [ExactMonadAttach m]

/-- The bad flag of `withProgramming` is monotone: once set, every query keeps it set. -/
lemma withProgramming_bad_monotone
    (so : QueryImpl spec m) (policy : ProgrammingPolicy spec) (t : spec.Domain)
    (cache : spec.QueryCache) (z)
    (hz : z ∈ support ((so.withProgramming policy t).run (cache, true))) :
    z.2.2 = true := by
  simpa [withProgramming] using withCachingAux_aux_inv_of_mem
    (hit := fun _ _ _ bad => bad)
    (miss := fun (t : spec.Domain) (_ : spec.QueryCache) (bad : Bool) =>
      match policy t with
      | some v => (pure (v, true) : m (spec.Range t × Bool))
      | none => (fun u => (u, bad)) <$> so t)
    (inv := fun bad => bad = true)
    (fun _ _ _ _ hbad => hbad)
    (by
      intro t _ bad hbad p hp
      cases hpol : policy t with
      | some v => rw [show p = (v, true) by simpa [hpol] using hp]
      | none =>
          simp only [hpol] at hp
          rw [support_map] at hp
          rcases hp with ⟨u, _, hp⟩
          rw [← hp, hbad])
    rfl hz

/-- `PreservesInv` packaging of `withProgramming_bad_monotone` for `ProbComp`. -/
lemma PreservesInv.withProgramming_bad
    {ι₀ : Type} {spec₀ : OracleSpec.{0, 0} ι₀} [DecidableEq ι₀]
    (so : QueryImpl spec₀ ProbComp) (policy : ProgrammingPolicy spec₀) :
    QueryImpl.PreservesInv (so.withProgramming policy)
      (fun (s : spec₀.QueryCache × Bool) => s.2 = true) := by
  rintro t ⟨cache, _⟩ rfl
  exact withProgramming_bad_monotone so policy t cache

/-- The bad flag of `withCachingTrackingPolicy` is monotone: once set, every query keeps it
set. -/
lemma withCachingTrackingPolicy_bad_monotone
    (so : QueryImpl spec m) (policy : ProgrammingPolicy spec) (t : spec.Domain)
    (cache : spec.QueryCache) (z)
    (hz : z ∈ support ((so.withCachingTrackingPolicy policy t).run (cache, true))) :
    z.2.2 = true := by
  simpa [withCachingTrackingPolicy] using withCachingAux_aux_inv_of_mem
    (hit := fun _ _ _ bad => bad)
    (miss := fun (t : spec.Domain) (_ : spec.QueryCache) (bad : Bool) =>
      (fun u => (u, if (policy t).isSome then true else bad)) <$> so t)
    (inv := fun bad => bad = true)
    (fun _ _ _ _ hbad => hbad)
    (by
      intro t _ bad hbad p hp
      rw [support_map] at hp
      rcases hp with ⟨u, _, hp⟩
      rw [← hp]
      by_cases hpol : (policy t).isSome <;> simp [hpol, hbad])
    rfl hz

/-- `PreservesInv` packaging of `withCachingTrackingPolicy_bad_monotone` for `ProbComp`. -/
lemma PreservesInv.withCachingTrackingPolicy_bad
    {ι₀ : Type} {spec₀ : OracleSpec.{0, 0} ι₀} [DecidableEq ι₀]
    (so : QueryImpl spec₀ ProbComp) (policy : ProgrammingPolicy spec₀) :
    QueryImpl.PreservesInv (so.withCachingTrackingPolicy policy)
      (fun (s : spec₀.QueryCache × Bool) => s.2 = true) := by
  rintro t ⟨cache, _⟩ rfl
  exact withCachingTrackingPolicy_bad_monotone so policy t cache

end QueryImpl

variable [DecidableEq ι]

/-! ## `withProgramming empty` ≡ `withCaching` (cache-side projection) -/

namespace OracleComp.ProgramLogic.Relational

variable {α : Type}

/-- With the empty policy, `withProgramming` is `withCaching` with an unused flag: discarding the
flag from the run of `so.withProgramming ProgrammingPolicy.empty` from `(cache, bad)` gives the
run of `so.withCaching` from `cache`. The two computations are equal. -/
theorem withProgramming_empty_run_proj_eq
    {ι : Type} [DecidableEq ι] {spec : OracleSpec ι} (so : QueryImpl spec ProbComp)
    (oa : OracleComp spec α) (cache : spec.QueryCache) (bad : Bool) :
    Prod.map id Prod.fst <$>
        (simulateQ (so.withProgramming ProgrammingPolicy.empty) oa).run (cache, bad) =
      (simulateQ so.withCaching oa).run cache := by
  simpa [QueryImpl.withProgramming, ProgrammingPolicy.empty] using
    (QueryImpl.withCachingAux_run_proj_eq
      (base := so)
      (hit := fun _ _ _ bad => bad)
      (miss := fun (t : spec.Domain) (_ : spec.QueryCache) (bad : Bool) =>
        (fun u => (u, bad)) <$> so t)
      (hmiss := by simp)
      (oa := oa) (cache := cache) (q := bad))

/-- `run'` projection corollary of `withProgramming_empty_run_proj_eq`. -/
theorem withProgramming_empty_run'_eq
    {ι : Type} [DecidableEq ι] {spec : OracleSpec ι} (so : QueryImpl spec ProbComp)
    (oa : OracleComp spec α) (cache : spec.QueryCache) (bad : Bool) :
    (simulateQ (so.withProgramming ProgrammingPolicy.empty) oa).run' (cache, bad) =
      (simulateQ so.withCaching oa).run' cache := by
  have hmap := congrArg (fun p => Prod.fst <$> p)
    (withProgramming_empty_run_proj_eq so oa cache bad)
  simpa only [StateT.run'_eq, Functor.map_map, Function.comp_def, Prod.map, id_eq] using hmap

/-! ## `withCachingTrackingPolicy` ≡ `withCaching` (cache-side projection) -/

/-- Discarding the flag from the run of `so.withCachingTrackingPolicy policy` from `(cache, bad)`
gives the run of `so.withCaching` from `cache`, for every policy and every initial flag. The two
computations are equal. The handler `so` answers in any `OracleComp spec'`. -/
theorem withCachingTrackingPolicy_run_proj_eq'
    {ι ι' : Type} [DecidableEq ι] {spec : OracleSpec ι} {spec' : OracleSpec ι'}
    (so : QueryImpl spec (OracleComp spec')) (policy : ProgrammingPolicy spec)
    (oa : OracleComp spec α) (cache : spec.QueryCache) (bad : Bool) :
    Prod.map id Prod.fst <$>
        (simulateQ (so.withCachingTrackingPolicy policy) oa).run (cache, bad) =
      (simulateQ so.withCaching oa).run cache := by
  simpa [QueryImpl.withCachingTrackingPolicy] using
    (QueryImpl.withCachingAux_run_proj_eq
      (base := so)
      (hit := fun _ _ _ bad => bad)
      (miss := fun (t : spec.Domain) (_ : spec.QueryCache) (bad : Bool) =>
        (fun u => (u, if (policy t).isSome then true else bad)) <$> so t)
      (hmiss := by simp)
      (oa := oa) (cache := cache) (q := bad))

/-- `run'` projection corollary of `withCachingTrackingPolicy_run_proj_eq'`. -/
theorem withCachingTrackingPolicy_run'_eq'
    {ι ι' : Type} [DecidableEq ι] {spec : OracleSpec ι} {spec' : OracleSpec ι'}
    (so : QueryImpl spec (OracleComp spec')) (policy : ProgrammingPolicy spec)
    (oa : OracleComp spec α) (cache : spec.QueryCache) (bad : Bool) :
    (simulateQ (so.withCachingTrackingPolicy policy) oa).run' (cache, bad) =
      (simulateQ so.withCaching oa).run' cache := by
  have hmap := congrArg (fun p => Prod.fst <$> p)
    (withCachingTrackingPolicy_run_proj_eq' so policy oa cache bad)
  simpa only [StateT.run'_eq, Functor.map_map, Function.comp_def, Prod.map, id_eq] using hmap

/-- `ProbComp` specialization of `withCachingTrackingPolicy_run_proj_eq'`. -/
theorem withCachingTrackingPolicy_run_proj_eq
    {ι : Type} [DecidableEq ι] {spec : OracleSpec ι}
    (so : QueryImpl spec ProbComp) (policy : ProgrammingPolicy spec)
    (oa : OracleComp spec α) (cache : spec.QueryCache) (bad : Bool) :
    Prod.map id Prod.fst <$>
        (simulateQ (so.withCachingTrackingPolicy policy) oa).run (cache, bad) =
      (simulateQ so.withCaching oa).run cache :=
  withCachingTrackingPolicy_run_proj_eq' so policy oa cache bad

/-- `ProbComp` specialization of `withCachingTrackingPolicy_run'_eq'`. -/
theorem withCachingTrackingPolicy_run'_eq
    {ι : Type} [DecidableEq ι] {spec : OracleSpec ι}
    (so : QueryImpl spec ProbComp) (policy : ProgrammingPolicy spec)
    (oa : OracleComp spec α) (cache : spec.QueryCache) (bad : Bool) :
    (simulateQ (so.withCachingTrackingPolicy policy) oa).run' (cache, bad) =
      (simulateQ so.withCaching oa).run' cache :=
  withCachingTrackingPolicy_run'_eq' so policy oa cache bad

/-! ### Forward query bounds for `withCachingTrackingPolicy`

Tracking the bad flag adds no queries. Every cache miss still runs `so t`, including misses at
programmed indices. Projecting away the flag recovers the cached computation
(`withCachingTrackingPolicy_run_proj_eq'`). The same per-handler hypotheses therefore suffice for
its total, predicate, and per-index bounds. -/

theorem isTotalQueryBound_run_simulateQ_withCachingTrackingPolicy
    {ι ι' : Type} [DecidableEq ι] {spec : OracleSpec ι} {spec' : OracleSpec ι'}
    (so : QueryImpl spec (OracleComp spec')) (policy : ProgrammingPolicy spec)
    {oa : OracleComp spec α} {n : ℕ}
    (h : OracleComp.IsTotalQueryBound oa n)
    (hstep : ∀ t, OracleComp.IsTotalQueryBound (so t) 1)
    (cache : spec.QueryCache) (bad : Bool) :
    OracleComp.IsTotalQueryBound
      ((simulateQ (so.withCachingTrackingPolicy policy) oa).run (cache, bad)) n :=
  (OracleComp.isTotalQueryBound_iff_of_map_eq
      (withCachingTrackingPolicy_run_proj_eq' so policy oa cache bad)).mpr
    (OracleComp.IsTotalQueryBound.simulateQ_run_withCaching
      (spec := spec) (spec' := spec') so h hstep cache)

theorem isQueryBoundP_run_simulateQ_withCachingTrackingPolicy
    {ι ι' : Type} [DecidableEq ι] {spec : OracleSpec ι} {spec' : OracleSpec ι'}
    (so : QueryImpl spec (OracleComp spec')) (policy : ProgrammingPolicy spec)
    {oa : OracleComp spec α}
    {p : ι → Prop} [DecidablePred p] {q : ι' → Prop} [DecidablePred q] {n : ℕ}
    (h : OracleComp.IsQueryBoundP oa p n)
    (hstep_p : ∀ t, p t → OracleComp.IsQueryBoundP (so t) q 1)
    (hstep_np : ∀ t, ¬ p t → OracleComp.IsQueryBoundP (so t) q 0)
    (cache : spec.QueryCache) (bad : Bool) :
    OracleComp.IsQueryBoundP
      ((simulateQ (so.withCachingTrackingPolicy policy) oa).run (cache, bad)) q n :=
  (OracleComp.isQueryBoundP_iff_of_map_eq
      (withCachingTrackingPolicy_run_proj_eq' so policy oa cache bad)).mpr
    (OracleComp.IsQueryBoundP.simulateQ_run_withCaching so h hstep_p hstep_np cache)

theorem isPerIndexQueryBound_run_simulateQ_withCachingTrackingPolicy
    {ι : Type} [DecidableEq ι] {spec : OracleSpec ι}
    (so : QueryImpl spec (OracleComp spec)) (policy : ProgrammingPolicy spec)
    {oa : OracleComp spec α} {qb : ι → ℕ}
    (h : OracleComp.IsPerIndexQueryBound oa qb)
    (hstep : ∀ t, OracleComp.IsPerIndexQueryBound (so t) (Function.update 0 t 1))
    (cache : spec.QueryCache) (bad : Bool) :
    OracleComp.IsPerIndexQueryBound
      ((simulateQ (so.withCachingTrackingPolicy policy) oa).run (cache, bad)) qb :=
  (OracleComp.isPerIndexQueryBound_iff_of_map_eq
      (withCachingTrackingPolicy_run_proj_eq' so policy oa cache bad)).mpr
    (OracleComp.IsPerIndexQueryBound.simulateQ_run_withCaching so h hstep cache)

/-! ### Forward query bounds for `withProgramming`

A cache hit or a value supplied by the policy answers the query locally. If both lookups miss,
the step runs `so t` once, including every target query it issues. For example, transferring
a total bound from the source computation requires a bound of one on each `so t`. The predicate
and per-index theorems impose the corresponding bounds on the queries each handler may issue. -/

section WithProgrammingBounds

variable {ι ι' : Type} [DecidableEq ι] {spec : OracleSpec ι} {spec' : OracleSpec ι'}

private lemma isTotalQueryBound_run_withProgramming
    (so : QueryImpl spec (OracleComp spec')) (policy : ProgrammingPolicy spec)
    (t : spec.Domain) {n : ℕ} (h : OracleComp.IsTotalQueryBound (so t) n)
    (s : spec.QueryCache × Bool) :
    OracleComp.IsTotalQueryBound ((so.withProgramming policy t).run s) n := by
  obtain ⟨cache, _⟩ := s
  simp only [QueryImpl.withProgramming_apply, StateT.run_mk]
  cases cache t with
  | some _ => exact OracleComp.isTotalQueryBound_pure _ _
  | none =>
    cases policy t with
    | some _ =>
      exact (OracleComp.isTotalQueryBound_map_iff _ _ _).mpr
        (OracleComp.isTotalQueryBound_pure _ _)
    | none =>
      exact (OracleComp.isTotalQueryBound_map_iff _ _ _).mpr
        ((OracleComp.isTotalQueryBound_map_iff _ _ _).mpr h)

private lemma isQueryBoundP_run_withProgramming
    (so : QueryImpl spec (OracleComp spec')) (policy : ProgrammingPolicy spec)
    (t : spec.Domain) {q : ι' → Prop} [DecidablePred q] {n : ℕ}
    (h : OracleComp.IsQueryBoundP (so t) q n) (s : spec.QueryCache × Bool) :
    OracleComp.IsQueryBoundP ((so.withProgramming policy t).run s) q n := by
  obtain ⟨cache, _⟩ := s
  simp only [QueryImpl.withProgramming_apply, StateT.run_mk]
  cases cache t with
  | some _ => exact OracleComp.isQueryBoundP_pure _ _ _
  | none =>
    cases policy t with
    | some _ =>
      exact (OracleComp.isQueryBoundP_map_iff (p := q) _ _ _).mpr
        (OracleComp.isQueryBoundP_pure _ _ _)
    | none =>
      exact (OracleComp.isQueryBoundP_map_iff (p := q) _ _ _).mpr
        ((OracleComp.isQueryBoundP_map_iff (p := q) _ _ _).mpr h)

private lemma isPerIndexQueryBound_run_withProgramming
    (so : QueryImpl spec (OracleComp spec)) (policy : ProgrammingPolicy spec) (t : spec.Domain)
    {qb : ι → ℕ} (h : OracleComp.IsPerIndexQueryBound (so t) qb) (s : spec.QueryCache × Bool) :
    OracleComp.IsPerIndexQueryBound ((so.withProgramming policy t).run s) qb := by
  obtain ⟨cache, _⟩ := s
  simp only [QueryImpl.withProgramming_apply, StateT.run_mk]
  cases cache t with
  | some _ => exact OracleComp.isPerIndexQueryBound_pure _ _
  | none =>
    cases policy t with
    | some _ =>
      exact (OracleComp.isPerIndexQueryBound_map_iff _ _ _).mpr
        (OracleComp.isPerIndexQueryBound_pure _ _)
    | none =>
      exact (OracleComp.isPerIndexQueryBound_map_iff _ _ _).mpr
        ((OracleComp.isPerIndexQueryBound_map_iff _ _ _).mpr h)

theorem isTotalQueryBound_run_simulateQ_withProgramming
    (so : QueryImpl spec (OracleComp spec')) (policy : ProgrammingPolicy spec)
    {oa : OracleComp spec α} {n : ℕ}
    (h : OracleComp.IsTotalQueryBound oa n)
    (hstep : ∀ t, OracleComp.IsTotalQueryBound (so t) 1)
    (cache : spec.QueryCache) (bad : Bool) :
    OracleComp.IsTotalQueryBound
      ((simulateQ (so.withProgramming policy) oa).run (cache, bad)) n :=
  OracleComp.IsTotalQueryBound.simulateQ_run_of_step h
    (fun t s => isTotalQueryBound_run_withProgramming so policy t (hstep t) s) (cache, bad)

theorem isQueryBoundP_run_simulateQ_withProgramming
    (so : QueryImpl spec (OracleComp spec')) (policy : ProgrammingPolicy spec)
    {oa : OracleComp spec α}
    {p : ι → Prop} [DecidablePred p] {q : ι' → Prop} [DecidablePred q] {n : ℕ}
    (h : OracleComp.IsQueryBoundP oa p n)
    (hstep_p : ∀ t, p t → OracleComp.IsQueryBoundP (so t) q 1)
    (hstep_np : ∀ t, ¬ p t → OracleComp.IsQueryBoundP (so t) q 0)
    (cache : spec.QueryCache) (bad : Bool) :
    OracleComp.IsQueryBoundP
      ((simulateQ (so.withProgramming policy) oa).run (cache, bad)) q n :=
  OracleComp.IsQueryBoundP.simulateQ_run_of_step h
    (fun t hp s => isQueryBoundP_run_withProgramming so policy t (hstep_p t hp) s)
    (fun t hnp s => isQueryBoundP_run_withProgramming so policy t (hstep_np t hnp) s)
    (cache, bad)

theorem isPerIndexQueryBound_run_simulateQ_withProgramming
    (so : QueryImpl spec (OracleComp spec)) (policy : ProgrammingPolicy spec)
    {oa : OracleComp spec α} {qb : ι → ℕ}
    (h : OracleComp.IsPerIndexQueryBound oa qb)
    (hstep : ∀ t, OracleComp.IsPerIndexQueryBound (so t) (Function.update 0 t 1))
    (cache : spec.QueryCache) (bad : Bool) :
    OracleComp.IsPerIndexQueryBound
      ((simulateQ (so.withProgramming policy) oa).run (cache, bad)) qb :=
  OracleComp.IsPerIndexQueryBound.simulateQ_run_of_uniform_step h
    (fun t s => isPerIndexQueryBound_run_withProgramming so policy t (hstep t) s) (cache, bad)

end WithProgrammingBounds

end OracleComp.ProgramLogic.Relational
