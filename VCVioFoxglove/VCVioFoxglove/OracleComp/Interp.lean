/-
Copyright (c) 2026 Julian Sutherland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/

module

public import Foxglove.Interp.Bernoulli.Sampling
public import Foxglove.Interp.Bernoulli.Monads.State
public import VCVio.OracleComp.OracleComp
public import VCVio.OracleComp.SimSemantics.Append

/-! # Interpreting `OracleComp` in Foxglove

VCVio's `OracleComp` programs, compiled down to Foxglove's free Bernoulli monad, so that
Foxglove's weakest precondition and its rules apply to them.

* `OracleBernoulliInterpretable`: an oracle spec whose queries are answered by coin flips, with
  `unifSpec` and `probSpec` answered by rejection sampling (`Interp.split`).  The instance for
  `coinSpec` is scoped, in `CoinSpec.lean`.
* `bernoulliImpl`: the handler answering each query by its coin-flip program, and `interp`,
  the compilation `simulateQ (bernoulliImpl spec)`, a monad morphism
  (`LawfulBernoulliInterpretable`).
* `sumStateImpl`: stateful handlers of two specs combine on the sum of the specs.

A stateful interpretation is a handler into `StateT σ BernoulliM`.  A program run through it
from state `s` is the `BernoulliM` program `lowerState s (simulateQ impl oa)`, which reports
the result paired with the final state. -/

public section

namespace Foxglove

namespace Interp

/-- An oracle spec whose queries can be answered by programs of coin flips. -/
class OracleBernoulliInterpretable {ι : Type} (spec : OracleSpec ι) where
  /-- The coin-flip program answering the query `op`. -/
  interp_op (op : spec.toPFunctor.A) : BernoulliM (spec.toPFunctor.B op)

/-- `unifSpec.query n` is answered by `split n`: bounded uniform sampling on `Fin (n + 1)` with
biased coins.  At each step it either selects the current value or advances to the next, and
it finishes within `n` flips. -/
instance : OracleBernoulliInterpretable unifSpec where
  interp_op := split

/-- `probSpec.query (n, m)` is answered by `split m`, uniform on `Fin (m + 1)`.  The first
component is unused, as in `probSpec` itself. -/
instance : OracleBernoulliInterpretable probSpec where
  interp_op q := split q.2

open OracleBernoulliInterpretable in
/-- A query to a sum of specs is answered by the summand it belongs to. -/
instance {ι ι' : Type} {spec₁ : OracleSpec ι} {spec₂ : OracleSpec ι'}
    [OracleBernoulliInterpretable spec₁] [OracleBernoulliInterpretable spec₂] :
    OracleBernoulliInterpretable (spec₁ + spec₂) where
  interp_op op := match op with
    | .inl a => interp_op a
    | .inr a => interp_op a

/-- The stateless handler of an interpretable spec: each query is answered by its coin-flip
program. -/
@[expose] def bernoulliImpl {ι : Type} (spec : OracleSpec ι) [OracleBernoulliInterpretable spec] :
    QueryImpl spec BernoulliM where
  toFun := OracleBernoulliInterpretable.interp_op

/-- The compilation of an `OracleComp` program to coin flips: every query is replaced by the
program answering it. -/
@[expose] def interp {α ι : Type} {spec : OracleSpec ι} [OracleBernoulliInterpretable spec]
    (p : OracleComp spec α) : BernoulliM α :=
  simulateQ (bernoulliImpl spec) p

/-- `OracleComp` programs over an interpretable spec are Foxglove programs. -/
instance {ι : Type} {spec : OracleSpec ι} [OracleBernoulliInterpretable spec] :
    BernoulliInterpretable (OracleComp spec) where
  interp := interp

/-- `interp` is a monad morphism, so the `wp` rules for `pure` and `>>=` apply to `OracleComp`
programs directly. -/
instance {ι : Type} {spec : OracleSpec ι} [OracleBernoulliInterpretable spec] :
    LawfulBernoulliInterpretable (OracleComp spec) where
  interp_pure _ := rfl
  interp_bind t f := simulateQ_bind _ t f

lemma interp_def {α ι : Type} {spec : OracleSpec ι} [OracleBernoulliInterpretable spec]
    (p : OracleComp spec α) :
    BernoulliInterpretable.interp p = simulateQ (bernoulliImpl spec) p := rfl

/-- Stateful handlers of two specs combine on the sum of the specs: each acts on its own
component of the product state (`onFst`, `onSnd`). -/
@[expose] def sumStateImpl {ι ι' σ₁ σ₂ : Type} {spec₁ : OracleSpec ι} {spec₂ : OracleSpec ι'}
    (impl₁ : QueryImpl spec₁ (StateT σ₁ BernoulliM))
    (impl₂ : QueryImpl spec₂ (StateT σ₂ BernoulliM)) :
    QueryImpl (spec₁ + spec₂) (StateT (σ₁ × σ₂) BernoulliM) :=
  (QueryImpl.mk fun a ↦ onFst (impl₁ a) : QueryImpl spec₁ (StateT (σ₁ × σ₂) BernoulliM)) +
    (QueryImpl.mk fun b ↦ onSnd (impl₂ b) : QueryImpl spec₂ (StateT (σ₁ × σ₂) BernoulliM))

end Interp

end Foxglove
