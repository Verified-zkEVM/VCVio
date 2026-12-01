/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/

module
public import VCVio.OracleComp.StatefulOracle.Basic
public import VCVio.OracleComp.QueryTracking.ProgrammingOracle

/-!
# Programmable oracles

The game installs a program between stages. A cached oracle installs a programming policy when
its answers agree with the cache. `QueryImpl.withProgramming` instead programs answers during
individual queries and sets a bad flag when the policy supplies an answer on a cache miss.
-/

public section

open OracleComp OracleSpec

universe v w

/-- A stateful oracle with a programming step that the game can perform between stages.
The oracle chooses the program type and decides which updates to accept. -/
structure ProgrammableOracle {ι ν : Type*} (I : OracleSpec ν) (spec : OracleSpec.{_, v} ι)
    extends StatefulOracle I spec where
  /-- The proposed updates supported by the oracle. -/
  Program : Type w
  /-- Return the updated state, or `none` if the oracle declines the program. -/
  install : Program → State → Option State

namespace ProgrammableOracle

section Cached

variable {ι : Type} {spec : OracleSpec.{0, 0} ι}

/-- Answer from the programming policy first, then from the original cache. -/
@[expose] def overlay (program : ProgrammingPolicy spec) (state : spec.QueryCache) :
    spec.QueryCache :=
  .ofFn fun q => program q <|> state q

@[simp]
theorem overlay_apply (program : ProgrammingPolicy spec) (state : spec.QueryCache) (q : ι) :
    overlay program state q = (program q <|> state q) := rfl

variable [DecidableEq ι] [∀ q, SampleableType (spec.Range q)]

open Classical in
/-- A lazy random oracle that installs a programming policy. The policy may answer a key that the
cache already holds if both answers agree. A conflicting answer causes installation to fail.
Queries outside the policy keep their lazy-sampling behavior. -/
@[expose] noncomputable def cached (spec : OracleSpec.{0, 0} ι)
    [∀ q, SampleableType (spec.Range q)] : ProgrammableOracle unifSpec spec where
  toStatefulOracle := .cached spec
  Program := ProgrammingPolicy spec
  install program state :=
    if ∀ q u, program q = some u → state q = none ∨ state q = some u then
      some (overlay program state)
    else none

/-- Installation succeeds exactly when every programmed answer agrees with the old cache at
that key or fills an empty entry. -/
theorem cached_install_eq_some_iff (program : ProgrammingPolicy spec)
    (state updated : spec.QueryCache) :
    (cached spec).install program state = some updated ↔
      overlay program state = updated ∧
        ∀ q u, program q = some u → state q = none ∨ state q = some u := by
  simp only [cached]
  split <;> simp_all

/-- The empty policy installs in every state and returns that state. -/
@[simp]
theorem cached_install_empty (state : spec.QueryCache) :
    (cached spec).install ProgrammingPolicy.empty state = some state := by
  rw [cached_install_eq_some_iff]
  exact ⟨QueryCache.ext fun q => rfl, by simp⟩

/-- A policy that programs only fresh keys installs. -/
theorem cached_install_of_fresh (state : spec.QueryCache) (program : ProgrammingPolicy spec)
    (h : ∀ q u, program q = some u → state q = none) :
    (cached spec).install program state = some (overlay program state) := by
  rw [cached_install_eq_some_iff]
  exact ⟨rfl, fun q u hq => Or.inl (h q u hq)⟩

/-- A query to a programmed key returns the programmed answer and leaves the state unchanged. -/
theorem cached_impl_programmed {state updated : spec.QueryCache}
    {program : ProgrammingPolicy spec} {q : ι} {answer : spec.Range q}
    (hInstall : (cached spec).install program state = some updated)
    (hLookup : program q = some answer) :
    ((cached spec).impl q).run updated = (pure (answer, updated) : ProbComp _) := by
  obtain ⟨rfl, -⟩ := (cached_install_eq_some_iff _ _ _).mp hInstall
  exact QueryImpl.withCaching_run_some _ (by simp [hLookup])

/-- At a key outside the policy, the oracle has the old query behavior with the policy still
installed in the resulting cache. -/
theorem cached_impl_unprogrammed {state updated : spec.QueryCache}
    {program : ProgrammingPolicy spec} {q : ι}
    (hInstall : (cached spec).install program state = some updated)
    (hLookup : program q = none) :
    ((cached spec).impl q).run updated =
      Prod.map id (overlay program) <$> ((cached spec).impl q).run state := by
  obtain ⟨rfl, -⟩ := (cached_install_eq_some_iff _ _ _).mp hInstall
  refine (QueryImpl.map_withCaching_run_of_commute _ (overlay program) (by simp [hLookup])
    fun u => QueryCache.ext fun key => ?_).symm
  by_cases he : key = q
  · subst key
    simp [hLookup]
  · simp [QueryCache.cacheQuery_of_ne _ _ he]

end Cached

variable {ι κ ν : Type*} {I : OracleSpec ν} {spec : OracleSpec.{_, v} ι}
  {other : OracleSpec.{_, v} κ}

/-- Route queries to their factors, which keep separate private states and share imports.
Each optional program updates its own factor. Installation succeeds if both updates succeed. -/
@[expose] def prod (a : ProgrammableOracle.{v, w} I spec) (b : ProgrammableOracle.{v, w} I other) :
    ProgrammableOracle.{v, w} I (spec + other) where
  toStatefulOracle := a.toStatefulOracle.prod b.toStatefulOracle
  Program := Option a.Program × Option b.Program
  install program state := do
    let left ← program.1.elim (some state.1) (fun p => a.install p state.1)
    let right ← program.2.elim (some state.2) (fun p => b.install p state.2)
    return (left, right)

/-- A program for the left oracle leaves the right oracle's state unchanged. -/
@[simp]
theorem prod_install_left (a : ProgrammableOracle.{v, w} I spec)
    (b : ProgrammableOracle.{v, w} I other) (p : a.Program) (s : a.State) (t : b.State) :
    (a.prod b).install (some p, none) (s, t) = (a.install p s).map (·, t) := by
  cases h : a.install p s <;> simp [prod, h]

/-- A program for the right oracle leaves the left oracle's state unchanged. -/
@[simp]
theorem prod_install_right (a : ProgrammableOracle.{v, w} I spec)
    (b : ProgrammableOracle.{v, w} I other) (p : b.Program) (s : a.State) (t : b.State) :
    (a.prod b).install (none, some p) (s, t) = (b.install p t).map (s, ·) := by
  cases h : b.install p t <;> simp [prod, h]

end ProgrammableOracle
