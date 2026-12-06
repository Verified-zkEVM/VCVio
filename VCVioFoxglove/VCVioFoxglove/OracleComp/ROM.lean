/-
Copyright (c) 2026 Julian Sutherland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/

module

public import VCVioFoxglove.OracleComp.Interp
public import VCVio.OracleComp.QueryTracking.CachingOracle

/-! # The random oracle in Foxglove

Lazily sampled random oracles, interpreted in Foxglove with the cache as state: `romSpec`
answers in `Fin (n + 1)`, and `hashSpec k : List Bool →ₒ BitVec k` answers with `k` fair
coins. -/

@[expose] public section
namespace Foxglove

namespace Interp

def romSpec (D : Type) (n : ℕ) : OracleSpec D := D →ₒ Fin (n + 1)

def romImpl (D : Type) [DecidableEq D] (n : ℕ) :
    QueryImpl (romSpec D n) (StateT (romSpec D n).QueryCache BernoulliM) :=
  QueryImpl.withCaching (QueryImpl.mk fun _ ↦ split n)

instance {D : Type} [DecidableEq D] {n : ℕ} :
    LawfulBernoulliInterpretableState (OracleComp (romSpec D n)) where
  st := (romSpec D n).QueryCache
  interp := simulateQ (romImpl D n)
  interp_pure _ := rfl
  interp_bind t f := simulateQ_bind _ t f

instance {D : Type} [DecidableEq D] {n : ℕ} :
    Inhabited (BernoulliInterpretableState.st (OracleComp (romSpec D n))) :=
  ⟨(∅ : (romSpec D n).QueryCache)⟩

abbrev hashSpec (k : ℕ) : OracleSpec (List Bool) := List Bool →ₒ BitVec k

def sampleBits : (k : ℕ) → BernoulliM (BitVec k)
  | 0 => pure 0#0
  | k + 1 => do
    let b ← flip half
    let v ← sampleBits k
    pure (BitVec.cons b v)

def hashImpl (k : ℕ) : QueryImpl (hashSpec k) (StateT (hashSpec k).QueryCache BernoulliM) :=
  QueryImpl.withCaching (QueryImpl.mk fun _ ↦ sampleBits k)

instance {k : ℕ} : LawfulBernoulliInterpretableState (OracleComp (hashSpec k)) where
  st := (hashSpec k).QueryCache
  interp := simulateQ (hashImpl k)
  interp_pure _ := rfl
  interp_bind t f := simulateQ_bind _ t f

instance {k : ℕ} : Inhabited (BernoulliInterpretableState.st (OracleComp (hashSpec k))) :=
  ⟨(∅ : (hashSpec k).QueryCache)⟩

end Interp

end Foxglove
