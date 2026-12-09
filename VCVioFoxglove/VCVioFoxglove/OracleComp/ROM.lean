/-
Copyright (c) 2026 Julian Sutherland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/

module

public import VCVioFoxglove.OracleComp.Interp
public import VCVio.OracleComp.QueryTracking.CachingOracle

/-! # The random oracle in Foxglove

Lazily sampled random oracles as stateful handlers into Foxglove's programs, with the cache as
state: `romImpl` answers in `Fin (n + 1)`, and `hashImpl k` answers `hashSpec k : List Bool →ₒ
BitVec k` with `k` fair coins.  Neither is an instance: a program over `hashSpec k` is run
through `hashImpl k` explicitly, as `lowerState c (simulateQ (hashImpl k) oa)`. -/

public section

namespace Foxglove

namespace Interp

/-- A random oracle with domain `D` answering in `Fin (n + 1)`. -/
@[expose] def romSpec (D : Type) (n : ℕ) : OracleSpec D := D →ₒ Fin (n + 1)

/-- The lazily sampled random oracle for `romSpec D n`.  A cache hit returns the stored answer.
A miss samples a fresh answer with `split n` and records it. -/
@[expose] def romImpl (D : Type) [DecidableEq D] (n : ℕ) :
    QueryImpl (romSpec D n) (StateT (romSpec D n).QueryCache BernoulliM) :=
  QueryImpl.withCaching (QueryImpl.mk fun _ ↦ split n)

/-- A random oracle from bit strings to `k` bits. -/
abbrev hashSpec (k : ℕ) : OracleSpec (List Bool) := List Bool →ₒ BitVec k

/-- `k` fair coins, as a bit vector. -/
@[expose] def sampleBits : (k : ℕ) → BernoulliM (BitVec k)
  | 0 => pure 0#0
  | k + 1 => do
    let b ← flip half
    let v ← sampleBits k
    pure (BitVec.cons b v)

/-- The lazily sampled random oracle for `hashSpec k`.  A cache hit returns the stored answer.
A miss samples a fresh answer with `sampleBits k` and records it. -/
@[expose] def hashImpl (k : ℕ) :
    QueryImpl (hashSpec k) (StateT (hashSpec k).QueryCache BernoulliM) :=
  QueryImpl.withCaching (QueryImpl.mk fun _ ↦ sampleBits k)

end Interp

end Foxglove
