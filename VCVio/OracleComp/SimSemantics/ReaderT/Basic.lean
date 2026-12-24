/-
Copyright (c) 2025 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
public import VCVio.OracleComp.SimSemantics.QueryImpl.Basic

/-!
# Reader-monad oracle handlers

A handler `so : QueryImpl spec (ReaderT ρ m)` answers each query with read access to a context
`r : ρ`, such as a key or a fixed table, that no query changes. `(simulateQ so oa).run r` runs
the computation `oa` with context `r`. This file defines combinators that merge reader handlers
into one handler whose context is the product of their contexts.

## Main definitions

* `QueryImpl.addReaderT impl₁ impl₂`: answers queries to `spec₁ + spec₂` in context `ρ₁ × ρ₂`;
  each side reads only its own component.
* `QueryImpl.sigmaReaderT impl`: the indexed version for `OracleSpec.sigma spec`, in context
  `(t : τ) → ρ t`.
* `QueryImpl.flattenReaderT impl`: a handler in `ReaderT ρ₁ (ReaderT ρ₂ m)` as a handler in
  `ReaderT (ρ₁ × ρ₂) m`.
-/

-- TODO: generalize these combinators to `MonadReader` once laws for it exist.

@[expose] public section

universe u v w x

open OracleSpec

namespace QueryImpl

/-- Combine a handler for `spec₁` in context `ρ₁` and a handler for `spec₂` in context `ρ₂`
into a handler for `spec₁ + spec₂` in context `ρ₁ × ρ₂`. A query to `spec₁` runs `impl₁` on the
first component of the context, and a query to `spec₂` runs `impl₂` on the second. This is the
binary version of `QueryImpl.sigmaReaderT`. -/
@[simps]
def addReaderT {ι₁ : Type u} {ι₂ : Type v}
    {spec₁ : OracleSpec.{u, w} ι₁} {spec₂ : OracleSpec.{v, w} ι₂}
    {m : Type w → Type x} {ρ₁ ρ₂ : Type w}
    (impl₁ : QueryImpl spec₁ (ReaderT ρ₁ m))
    (impl₂ : QueryImpl spec₂ (ReaderT ρ₂ m)) :
    QueryImpl (spec₁ + spec₂) (ReaderT (ρ₁ × ρ₂) m) where
  toFun
  | .inl t => ReaderT.mk fun s => (impl₁ t).run s.1
  | .inr t => ReaderT.mk fun s => (impl₂ t).run s.2

/-- Indexed version of `QueryImpl.addReaderT`. A query `⟨t, q⟩` runs `impl t q` on the `t`-th
component of the context `(t : τ) → ρ t`. All the handlers share the base monad `m`, which
cannot depend on `t`. -/
@[simps]
def sigmaReaderT {τ : Type} {ι : τ → Type _}
    {spec : (t : τ) → OracleSpec (ι t)}
    {m : Type _ → Type _} {ρ : τ → Type _}
    (impl : (t : τ) → QueryImpl (spec t) (ReaderT (ρ t) m)) :
    QueryImpl (OracleSpec.sigma spec) (ReaderT ((t : τ) → ρ t) m) where
  toFun
  | ⟨t, q⟩ => ReaderT.mk fun s => (impl t q).run (s t)

/-- Read a handler in `ReaderT ρ₁ (ReaderT ρ₂ m)` as a handler in `ReaderT (ρ₁ × ρ₂) m`. A query
in context `(r₁, r₂)` runs the original handler with outer context `r₁` and inner context `r₂`.
This is the reader version of `QueryImpl.flattenStateT` and `QueryImpl.flattenWriterT`. -/
@[simps]
def flattenReaderT {ι : Type u} {spec : OracleSpec.{u, v} ι}
    {m : Type v → Type w} {ρ₁ ρ₂ : Type v}
    (impl : QueryImpl spec (ReaderT ρ₁ (ReaderT ρ₂ m))) :
    QueryImpl spec (ReaderT (ρ₁ × ρ₂) m) where
  toFun t :=
    ReaderT.mk fun (r₁, r₂) => ((impl t).run r₁).run r₂

end QueryImpl
