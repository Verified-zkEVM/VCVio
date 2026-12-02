/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import VCVio.OracleComp.OracleComp
public import PolyFun.ITree.Basic

/-! # Embedding `OracleComp` into interaction trees

`OracleComp spec α` is the inductive free monad on `spec.toPFunctor`: a computation is a tree of
queries in which every path is finite and ends in a returned value. `ITree spec.toPFunctor α`,
PolyFun's interaction trees, is the coinductive counterpart on the same polynomial functor: its
trees may query forever. This file defines the embedding `OracleComp.toITree` of computations
into interaction trees.

Only this direction is defined. A map back would exist only on interaction trees that
terminate, and it would need a well-foundedness argument that this file does not give.

## Main definitions

* `OracleComp.toITree`: the interaction tree of a computation, sending `pure x` to
  `ITree.pure x` and a query `t` with continuation `k` to `ITree.query t (toITree ∘ k)`.

## Main statements

* `OracleComp.toITree_pure`, `OracleComp.toITree_queryBind`: the two defining equations.
  `toITree_pure` is a `@[simp]` lemma.
-/

@[expose] public section

universe u

namespace OracleComp

variable {ι : Type u} {spec : OracleSpec.{u, u} ι} {α β : Type u}

/-- Embed an `OracleComp spec α` into the corresponding `ITree`. Each `pure x`
becomes `ITree.pure x`; each `queryBind t k` becomes `ITree.query t (toITree ∘ k)`.
The recursion is structural on `OracleComp` (which is an inductive free monad),
so productivity is automatic. -/
def toITree (oa : OracleComp spec α) : ITree spec.toPFunctor α :=
  oa.recOn (motive := fun _ => ITree spec.toPFunctor α)
    ITree.pure
    (fun t _k ih => ITree.query (F := spec.toPFunctor) t ih)

@[simp] theorem toITree_pure (x : α) :
    toITree (pure x : OracleComp spec α) = ITree.pure x := rfl

/-- A query `t` with continuation `k` becomes the interaction-tree query `t` whose continuation
embeds `k u` for each answer `u`. -/
theorem toITree_queryBind (t : spec.Domain) (k : spec.Range t → OracleComp spec α) :
    toITree (queryBind t k) = ITree.query (F := spec.toPFunctor) t (fun u => toITree (k u)) :=
  rfl

end OracleComp
