/-
Copyright (c) 2026 Julian Sutherland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/

module

public import Foxglove.Interp.Bernoulli.Sampling
public import VCVio.OracleComp.OracleComp
public import VCVio.OracleComp.SimSemantics.Append

/-! # Interpreting `OracleComp` in Foxglove

VCVio's `OracleComp` programs, compiled down to Foxglove's free Bernoulli monad, so that
Foxglove's weakest precondition and its rules apply to them.

* `OracleBernoulliInterpretable`: an oracle spec whose queries are answered by coin flips, with
  `unifSpec` answered by rejection sampling (`Interp.split`).
* `interp`: the compilation, a monad morphism (`LawfulBernoulliInterpretable`).
* `sumInterpState`: stateful interpretations of two specs combine on the sum of the specs. -/

@[expose] public section



namespace Foxglove

namespace Interp

/-- An oracle spec whose operations can be implemented by Bernoulli coin flips. -/
class OracleBernoulliInterpretable {α : Type} (oSpec : OracleSpec α) where
  interp_op (op : oSpec.toPFunctor.A) : BernoulliM (oSpec.toPFunctor.B op)

instance : OracleBernoulliInterpretable unifSpec where
  interp_op := split

open OracleBernoulliInterpretable in
instance {α β} {oSpec₁ : OracleSpec α} {oSpec₂ : OracleSpec β} [OracleBernoulliInterpretable oSpec₁]
    [OracleBernoulliInterpretable oSpec₂]
  : OracleBernoulliInterpretable (oSpec₁ + oSpec₂) where
  interp_op op := match op with
                    | .inl a => interp_op a
                    | .inr a => interp_op a

open OracleBernoulliInterpretable in
def interp {α β} {oSpec : OracleSpec β} [OracleBernoulliInterpretable oSpec] (p : OracleComp oSpec α)
      : BernoulliM α :=
  match p with
   | PFunctor.FreeM.pure a => pure a
   | PFunctor.FreeM.liftBind op f => bind (interp_op op) (fun x => interp (f x))

instance {α} {oSpec : OracleSpec α} [OracleBernoulliInterpretable oSpec] :
  BernoulliInterpretable (OracleComp oSpec) where
    interp := interp

open OracleBernoulliInterpretable in
/-- `interp` is a monad morphism, by induction on the free monad: the `wp` rules for `pure`
and `>>=` apply to `OracleComp` programs directly. -/
instance {α} {oSpec : OracleSpec α} [OracleBernoulliInterpretable oSpec] :
    LawfulBernoulliInterpretable (OracleComp oSpec) where
  interp_pure _ := rfl
  interp_bind t f := by
    induction t with
    | pure a => rfl
    | queryBind op k ih =>
      show (interp_op op >>= fun x ↦ BernoulliInterpretable.interp (k x >>= f))
        = (interp_op op >>= fun x ↦ BernoulliInterpretable.interp (k x))
          >>= fun a ↦ BernoulliInterpretable.interp (f a)
      simp only [ih, bind_assoc]

instance (priority := low) sumInterpState {ι ι'} {spec₁ : OracleSpec ι} {spec₂ : OracleSpec ι'}
    [i₁ : LawfulBernoulliInterpretableState (OracleComp spec₁)]
    [i₂ : LawfulBernoulliInterpretableState (OracleComp spec₂)] :
    LawfulBernoulliInterpretableState (OracleComp (spec₁ + spec₂)) where
  st := i₁.st × i₂.st
  interp := simulateQ
    ((QueryImpl.mk fun a ↦ liftFst (σ₂ := i₂.st) (i₁.interp (query a : OracleComp spec₁ _)) :
        QueryImpl spec₁ (StateT (i₁.st × i₂.st) BernoulliM)) +
     (QueryImpl.mk fun b ↦ liftSnd (σ₁ := i₁.st) (i₂.interp (query b : OracleComp spec₂ _)) :
        QueryImpl spec₂ (StateT (i₁.st × i₂.st) BernoulliM)))
  interp_pure _ := rfl
  interp_bind t f := simulateQ_bind _ t f

instance {ι ι'} {spec₁ : OracleSpec ι} {spec₂ : OracleSpec ι'}
    [i₁ : LawfulBernoulliInterpretableState (OracleComp spec₁)]
    [i₂ : LawfulBernoulliInterpretableState (OracleComp spec₂)]
    [Inhabited i₁.st] [Inhabited i₂.st] :
    Inhabited (sumInterpState (spec₁ := spec₁) (spec₂ := spec₂)).st :=
  ⟨(default, default)⟩

end Interp

end Foxglove
