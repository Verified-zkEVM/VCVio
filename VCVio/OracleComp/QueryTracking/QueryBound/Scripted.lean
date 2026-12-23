/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.OracleComp.ProbComp.Basic
public import VCVio.OracleComp.EvalDist.Measure
public import VCVio.OracleComp.SimSemantics.QueryImpl.Basic
public import PolyFun.PFunctor.Handler.Charge

/-!
# Transferring query budgets through probabilistic observations

A public script supplies one row of replies per public call, so even repeated requests can
receive different answers. Private calls draw independently and leave the script untouched.
Equality in distribution for every script transfers a budget along supported private replies.
The receiving program inherits a bound on all prefixes when its draws have full support.
-/

public section

open OracleSpec PFunctor

namespace OracleComp

universe i j
variable {ι : Type i} {κ : Type j} {ε α C : Type} {I : OracleSpec.{i, 0} ι}
  {J : OracleSpec.{j, 0} κ} {E : OracleSpec.{0, 0} ε}

/-- Run a client from meter `s`, using the fallback after the public rows run out.
The observation includes the result, final charge and unused rows. -/
@[expose] def scriptedRun [Add C] (x : OracleComp (I + E) α) (draw : QueryImpl I ProbComp)
    (fallback : ∀ a, E a) (c : ι ⊕ ε → C) (s : C) (rows : List (∀ a, E a)) :
    ProbComp ((α × C) × List (∀ a, E a)) :=
  ((x.liftM ((draw.toHandler.scripted (E := E.toPFunctor) fallback).withCharge c)).run s).run rows

/-- Private sampling leaves the rows intact and charges the private request once. -/
theorem scriptedRun_private_bind [Add C] (i : ι) (k : I i → OracleComp (I + E) α)
    (draw : QueryImpl I ProbComp) (fallback : ∀ a, E a) (c : ι ⊕ ε → C)
    (s : C) (rows : List (∀ a, E a)) :
    scriptedRun (liftM ((I + E).query (.inl i)) >>= k) draw fallback c s rows =
      (draw i >>= fun b => scriptedRun (k b) draw fallback c (s + c (.inl i)) rows) := by
  simp only [scriptedRun, OracleComp.liftM_def, FreeM.liftM_bind, FreeM.liftM_liftObj,
    bind_map_left, StateT.run_bind, Handler.run_withCharge]
  change ((StateT.lift (draw i) : StateT (List (∀ a, E a)) ProbComp (I i)).run rows >>=
    fun p => scriptedRun (k p.1) draw fallback c (s + c (.inl i)) p.2) = _
  simp [StateT.run_lift]
  rfl

/-- Each public request consumes a fresh row, including when it repeats a previous input. -/
theorem scriptedRun_public_bind [Add C] (a : ε) (k : E a → OracleComp (I + E) α)
    (draw : QueryImpl I ProbComp) (fallback : ∀ a, E a) (c : ι ⊕ ε → C)
    (s : C) (row : ∀ a, E a) (rows : List (∀ a, E a)) :
    scriptedRun (liftM ((I + E).query (.inr a)) >>= k) draw fallback c s (row :: rows) =
      scriptedRun (k (row a)) draw fallback c (s + c (.inr a)) rows := by
  rfl

variable [Add C] [Zero C] [Preorder C] [CanonicallyOrderedAdd C]
  {x : OracleComp (I + E) α} {y : OracleComp (J + E) α}
  {draw : QueryImpl I ProbComp} {other : QueryImpl J ProbComp} {fallback : ∀ a, E a}
  {c : ι ⊕ ε → C} {d : κ ⊕ ε → C} {B s : C}

/-- Transfer a budget along exactly the answers the private samplers can produce.
The uniform requests inside each sampler give positive probability to every supported result. -/
theorem isChargeBoundUnder_of_scriptedRun_eq
    (obs : ∀ rows, scriptedRun x draw fallback c s rows =ᵈ scriptedRun y other fallback d s rows)
    (h : y.IsChargeBoundUnder d
      (fun a => MonadAttach.CanReturn
        (other.toHandler.scripted (E := E.toPFunctor) fallback a)) B s) :
    x.IsChargeBoundUnder c
      (fun a => MonadAttach.CanReturn
        (draw.toHandler.scripted (E := E.toPFunctor) fallback a)) B s := by
  refine FreeM.IsChargeBoundUnder.of_scripted (x := x) (y := y) (E := E.toPFunctor)
    (I := I.toPFunctor) (J := J.toPFunctor) (draw := draw.toHandler)
    (other := other.toHandler) (fallback := fallback) h
    (FreeM.programProgress_restrict_of_forall_exists ?_) ?_
  · rintro (a | a)
    · obtain ⟨b, hb⟩ := support_nonempty (draw a)
      exact ⟨b, (Handler.canReturn_scripted_inl ..).2 hb⟩
    · exact ⟨fallback a, Handler.canReturn_scripted_inr ..⟩
  · exact fun rows z hz => (support_eq_of_evalDistEq (obs rows)).subset hz

/-- Full support is needed only on the receiving side. A charge bound for the other program
then bounds every prefix, including those selected by rare private replies. -/
theorem isChargeBound_of_scriptedRun_eq
    (obs : ∀ rows, scriptedRun x draw fallback c s rows =ᵈ scriptedRun y other fallback d s rows)
    (full : ∀ a b, b ∈ support (draw a)) (h : y.IsChargeBound d B s) :
    x.IsChargeBound c B s := by
  have hu := isChargeBoundUnder_of_scriptedRun_eq obs (h.under _)
  refine (FreeM.isChargeBoundUnder_true_iff x).mp (hu.mono_allows ?_)
  rintro (a | a) b _
  · exact (Handler.canReturn_scripted_inl ..).2 (full a b)
  · exact Handler.canReturn_scripted_inr ..

end OracleComp
