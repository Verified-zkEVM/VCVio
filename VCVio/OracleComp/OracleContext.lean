/-
Copyright (c) 2025 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
public import VCVio.OracleComp.SimSemantics.Append

/-!
# Bundled Oracle Specs and Implementations

This file defines `OracleContext ι m`, which bundles a specification of oracles with input type
`ι` together with a handler that implements those oracles in the monad `m`. It lets a
definition carry its oracles and their implementation as one argument.

## Main definitions

* `OracleContext ι m`: an `OracleSpec ι` together with a `QueryImpl` of it in `m`.
* `OracleSpec.defaultContext spec`: the context whose handler `QueryImpl.id' spec` answers each
  query by making the same query in `OracleComp spec`.
* `OracleContext.ofImpl impl`: the context of a given handler.
* `O + O'`: the context with the oracles of both `O` and `O'`, each answered by its own handler.
-/

@[expose] public section

universe u v w

open OracleSpec OracleComp

/-- An `OracleContext ι m` bundles a specification `spec` of oracles with input set `ι`
and an implementation of the oracles in terms of the monad `m`. -/
structure OracleContext (ι : Type u) (m : Type v → Type w) : Type (max u v w + 1) where
  /-- The ambient oracles, with query inputs indexed by `ι`. -/
  spec : OracleSpec.{u,v} ι
  /-- The interpretation of each query to `spec` as a computation in `m`. -/
  impl : QueryImpl spec m

/-- Convert an `OracleSpec` into an `OracleContext` with `OracleComp` as the implementation monad,
using the identity implementation for queries. -/
@[reducible]
def OracleSpec.defaultContext {ι : Type u} (spec : OracleSpec ι) :
    OracleContext spec.Domain (OracleComp spec) where
  spec := spec
  impl := QueryImpl.id' spec

namespace OracleContext

instance {ι} {m : Type u → Type v} [Pure m] : Inhabited (OracleContext ι m) :=
  ⟨{ spec := ι →ₒ PUnit, impl := ⟨fun _ => pure PUnit.unit⟩ }⟩

variable {ι ι'} {spec : OracleSpec ι} {m : Type u → Type v}

/-- Convert a `QueryImpl` into an `OracleContext` by bundling the `OracleSpec` corresponding
to the particular implementation. -/
@[reducible] def ofImpl (impl : QueryImpl spec m) : OracleContext ι m where
  spec := spec
  impl := impl

/-- Combine two oracle contexts with the same target monad, giving access to both ambient
oracles and implementing queries to each independently. -/
@[reducible] protected def add (O : OracleContext ι m) (O' : OracleContext ι' m) :
    OracleContext (ι ⊕ ι') m where
  spec := O.spec + O'.spec
  impl := O.impl + O'.impl

instance : HAdd (OracleContext ι m) (OracleContext ι' m) (OracleContext (ι ⊕ ι') m) where
  hAdd := OracleContext.add

@[simp] lemma add_def (O : OracleContext ι m) (O' : OracleContext ι' m) :
    O + O' = O.add O' := rfl

lemma spec_add (O : OracleContext ι m) (O' : OracleContext ι' m) :
    (O + O').spec = O.spec + O'.spec := rfl

lemma impl_add (O : OracleContext ι m) (O' : OracleContext ι' m) :
    (O + O').impl = O.impl + O'.impl := rfl

end OracleContext
