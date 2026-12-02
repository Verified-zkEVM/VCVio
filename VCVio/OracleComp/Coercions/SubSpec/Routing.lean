/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import VCVio.OracleComp.Coercions.SubSpec
public import VCVio.OracleComp.SimSemantics.Append.Core
public import VCVio.OracleComp.MapLens

/-!
# Routing nested sum interfaces

Handlers and simulation laws that exchange, insert or merge oracle slots of nested sum
interfaces.
-/

public section

/-! ## Routing sum interfaces -/

namespace QueryImpl

variable {ι κ ν : Type} {a : OracleSpec ι} {b : OracleSpec κ} {c : OracleSpec ν}

/-- Route `(a + b) + c` queries to `(a + c) + b`. -/
@[expose, simps] def swapRight : QueryImpl ((a + b) + c) (OracleComp ((a + c) + b)) where
  toFun
  | .inl (.inl q) => query (spec := (a + c) + b) (.inl (.inl q))
  | .inl (.inr q) => query (spec := (a + c) + b) (.inr q)
  | .inr q => query (spec := (a + c) + b) (.inl (.inr q))

/-- Embed two oracle slots around an additional middle slot. -/
@[expose, simps] def insertMiddle : QueryImpl (a + b) (OracleComp ((a + c) + b)) where
  toFun
  | .inl q => query (spec := (a + c) + b) (.inl (.inl q))
  | .inr q => query (spec := (a + c) + b) (.inr q)

/-- Merge two copies of the right-hand oracle interface. -/
@[expose, simps] def mergeRight : QueryImpl (((a + c) + b) + c)
    (OracleComp ((a + b) + c)) where
  toFun
  | .inl (.inl (.inl q)) => query (spec := (a + b) + c) (.inl (.inl q))
  | .inl (.inl (.inr q)) => query (spec := (a + b) + c) (.inr q)
  | .inl (.inr q) => query (spec := (a + b) + c) (.inl (.inr q))
  | .inr q => query (spec := (a + b) + c) (.inr q)

end QueryImpl

namespace OracleComp

variable {ι κ ν α : Type} {a : OracleSpec ι} {b : OracleSpec κ} {c : OracleSpec ν}

/-- Exchange the last two oracle slots of a computation without changing its operations. -/
@[expose] def swapRight (p : OracleComp ((a + b) + c) α) : OracleComp ((a + c) + b) α :=
  simulateQ QueryImpl.swapRight p

/-- Reordering the handlers with the computation preserves its execution, including state. -/
theorem simulateQ_swapRight {m : Type → Type} [Monad m] [LawfulMonad m]
    (ha : QueryImpl a m) (hb : QueryImpl b m) (hc : QueryImpl c m)
    (p : OracleComp ((a + b) + c) α) :
    simulateQ ((ha + hc) + hb) p.swapRight = simulateQ ((ha + hb) + hc) p := by
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  intro q
  rcases q with (q | q) | q <;>
    simp [QueryImpl.swapRight_apply]

/-- Embed a computation without querying the additional middle oracle. -/
@[expose] def insertMiddle (p : OracleComp (a + b) α) : OracleComp ((a + c) + b) α :=
  simulateQ QueryImpl.insertMiddle p

/-- The unused slot does not affect the computation. -/
theorem simulateQ_insertMiddle {m : Type → Type} [Monad m] [LawfulMonad m]
    (ha : QueryImpl a m) (hb : QueryImpl b m) (hc : QueryImpl c m)
    (p : OracleComp (a + b) α) :
    simulateQ ((ha + hc) + hb) p.insertMiddle = simulateQ (ha + hb) p := by
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  intro q
  cases q <;> simp [QueryImpl.insertMiddle_apply]

/-- Route both copies of the right-hand interface to a single slot. -/
@[expose] def mergeRight (p : OracleComp (((a + c) + b) + c) α) :
    OracleComp ((a + b) + c) α := simulateQ QueryImpl.mergeRight p

/-- Merging identical oracle handlers preserves the interpreted computation, including state. -/
theorem simulateQ_mergeRight {m : Type → Type} [Monad m] [LawfulMonad m]
    (ha : QueryImpl a m) (hb : QueryImpl b m) (hc : QueryImpl c m)
    (p : OracleComp (((a + c) + b) + c) α) :
    simulateQ ((ha + hb) + hc) p.mergeRight = simulateQ (((ha + hc) + hb) + hc) p := by
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  intro q
  rcases q with ((q | q) | q) | q <;> simp [QueryImpl.mergeRight_apply]

end OracleComp

/-! ## Reassociating sum interfaces -/

namespace QueryImpl

universe u

variable {ι κ ν : Type*} {a : OracleSpec.{_, u} ι} {b : OracleSpec.{_, u} κ}
  {c : OracleSpec.{_, u} ν}

/-- Route `(a + b) + c` queries to `a + (b + c)`: the identity handler pulled back along the
associativity lens of the sum. -/
@[expose] def reassocRight : QueryImpl ((a + b) + c) (OracleComp (a + (b + c))) :=
  (QueryImpl.id' (a + (b + c))).comapLens
    (PFunctor.Lens.Equiv.sumAssoc (P := a.toPFunctor) (Q := b.toPFunctor)
      (R := c.toPFunctor)).toLens

@[simp] lemma reassocRight_apply_inl_inl (q : ι) :
    (reassocRight (b := b) (c := c)) (.inl (.inl q)) = query (spec := a + (b + c)) (.inl q) :=
  rfl

@[simp] lemma reassocRight_apply_inl_inr (q : κ) :
    (reassocRight (a := a) (c := c)) (.inl (.inr q)) =
      query (spec := a + (b + c)) (.inr (.inl q)) :=
  rfl

@[simp] lemma reassocRight_apply_inr (q : ν) :
    (reassocRight (a := a) (b := b)) (.inr q) = query (spec := a + (b + c)) (.inr (.inr q)) :=
  rfl

end QueryImpl

namespace OracleComp

universe u

variable {ι κ ν : Type*} {α : Type u} {a : OracleSpec.{_, u} ι} {b : OracleSpec.{_, u} κ}
  {c : OracleSpec.{_, u} ν}

/-- Regroup the oracle slots of a computation from `(a + b) + c` to `a + (b + c)` without changing
its operations. No `SubSpec` instance gives this direction. The opposite direction is the lift
`liftComp p ((a + b) + c)` through `OracleQuery.subSpec_add_assoc`. -/
@[expose] def reassocRight (p : OracleComp ((a + b) + c) α) : OracleComp (a + (b + c)) α :=
  simulateQ QueryImpl.reassocRight p

/-- Regrouping is transport along the associativity lens of the sum. -/
theorem reassocRight_eq_mapLens (p : OracleComp ((a + b) + c) α) :
    p.reassocRight = p.mapLens (PFunctor.Lens.Equiv.sumAssoc (P := a.toPFunctor)
      (Q := b.toPFunctor) (R := c.toPFunctor)).toLens :=
  (mapLens_eq_simulateQ _ p).symm

/-- Regrouping the handlers with the computation preserves its execution, including state. -/
theorem simulateQ_reassocRight {m : Type u → Type*} [Monad m] [LawfulMonad m]
    (ha : QueryImpl a m) (hb : QueryImpl b m) (hc : QueryImpl c m)
    (p : OracleComp ((a + b) + c) α) :
    simulateQ (ha + (hb + hc)) p.reassocRight = simulateQ ((ha + hb) + hc) p := by
  rw [reassocRight_eq_mapLens, OracleComp.simulateQ_mapLens]
  congr 1
  ext ((q | q) | q) : 1 <;> exact id_map _

end OracleComp
