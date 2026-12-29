/-
Copyright (c) 2024 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma, Quang Dao
-/

module
public import VCVio.CryptoFoundations.SecExp.Measure
public import VCVio.OracleComp.QueryTracking.QueryBound

/-!
# Security Experiments

This file defines `BoundedAdversary spec α β`, an adversary with oracle access to `spec`
bundled with a bound on the number of queries it makes to each oracle. It also re-exports the
Boolean hidden-bit lemmas of `VCVio.CryptoFoundations.SecExp.Measure`.

## Main definitions

* `BoundedAdversary spec α β`: a computation `α → OracleComp spec β` with a per-oracle query
  bound and the list of oracles it may query.
-/

@[expose] public section

universe u v w

open MeasureTheory OracleComp OracleSpec ENNReal Polynomial Prod

/-- An adversary with oracle access to `spec`, bundled with a bound on its queries. On every
input `x`, `run x` makes at most `qb i` queries at each index `i` on every execution path
(`OracleComp.IsPerIndexQueryBound`). The index of a query is its input: on a single function
oracle `A →ₒ B`, `qb a` bounds the queries at the point `a`, not all queries to the oracle. The
structure also lists the indices with a nonzero bound in `activeOracles`, which lets a reduction
enumerate them computably. -/
structure BoundedAdversary {ι : Type u} [DecidableEq ι]
    (spec : OracleSpec ι) (α β : Type u) where
  /-- The adversary's computation on an input, with access to the oracles of `spec`. -/
  run : α → OracleComp spec β
  /-- The per-index query bound: on every input, `run` makes at most `qb i` queries at index
  `i`. -/
  qb : ι → ℕ
  qb_isQueryBound (x : α) : IsPerIndexQueryBound (run x) (qb)
  /-- The indices the adversary may query, listed explicitly: exactly those with a nonzero query
  bound. -/
  activeOracles : List ι
  mem_activeOracles_iff (i : ι) : i ∈ activeOracles ↔ qb i ≠ 0

namespace BoundedAdversary

variable {ι : Type u} {spec : OracleSpec ι} {α β : Type u}

end BoundedAdversary
