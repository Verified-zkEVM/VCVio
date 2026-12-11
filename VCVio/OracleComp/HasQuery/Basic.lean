/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import VCVio.OracleComp.OracleQuery

/-!
# Basic `HasQuery` Capability

`HasQuery spec m` says that the monad `m` can make queries to the oracles in `spec`. Code that
needs only the ability to query, such as a scheme or an adversary, can be written for any such
`m` and then run in `OracleComp spec`, in a state or writer transformer over it, or in another
monad with the capability. The bare identifier `query` is exported and means `HasQuery.query`.

## Main definitions

* `HasQuery spec m`: the class of monads `m` that can query the oracles in `spec`.
* `HasQuery.instOracleQuery`: the primitive single-query syntax `OracleQuery spec` can query.
* `HasQuery.instOfMonadLift`: any monad with a lift from `OracleQuery spec` can query. This
  covers `OracleComp spec`, `OracleSpec.SubSpec` lifts and the standard monad transformers.

## Implementation notes

This file is kept small so that core syntax files, in particular
`VCVio.OracleComp.OracleComp`, can import it. It contains only the class, the `query` export
and the instances above. `QueryImpl`, `ProbComp` and monad-morphism APIs belong in files that
import it.
-/

@[expose] public section

universe u v w

/-- Capability to issue queries to the oracle family `spec` inside the ambient monad `m`. -/
class HasQuery {ι : Type u} (spec : OracleSpec.{u, v} ι) (m : Type v → Type w) where
  /-- Issue a single oracle query. -/
  query : (t : spec.Domain) → m (spec.Range t)

-- Re-export `HasQuery.query` as the bare identifier `query`. With
-- `OracleSpec.query` marked `protected`, the bare `query` resolves to
-- `HasQuery.query`, which yields a value in the ambient monad `m` and lets
-- Lean recover `spec` from the expected return type.
export HasQuery (query)

namespace HasQuery

variable {ι : Type u} {spec : OracleSpec.{u, v} ι} {m : Type v → Type w}

/-- The primitive single-query syntax `OracleQuery spec` has the obvious query capability. -/
instance instOracleQuery : HasQuery spec (OracleQuery spec) where
  query := OracleSpec.query

@[simp]
lemma instOracleQuery_query (t : spec.Domain) :
    HasQuery.query (spec := spec) (m := OracleQuery spec) t =
      OracleSpec.query t :=
  rfl

/-- Any lift of `OracleQuery spec` into `m` gives query capability in `m`. This is the
main bridge that makes `HasQuery` compose with `SubSpec` lifts and standard transformer lifts. -/
instance (priority := low) instOfMonadLift [MonadLiftT (OracleQuery spec) m] :
    HasQuery spec m where
  query t := liftM (OracleSpec.query t)

@[simp, grind =]
lemma instOfMonadLift_query [MonadLiftT (OracleQuery spec) m] (t : spec.Domain) :
    HasQuery.query (spec := spec) (m := m) t =
      liftM (OracleSpec.query t) :=
  rfl

end HasQuery
