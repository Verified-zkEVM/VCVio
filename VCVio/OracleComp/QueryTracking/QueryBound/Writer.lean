/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.OracleComp.QueryTracking.QueryBound.Weighted
import PolyFun.Control.Monad.Hom.Writer

/-!
# Charge bounds for handlers that keep a transcript

Erasing a handler's log changes only its result. Thus its query budget transfers by the
ordinary substitution rule, including at requests with no possible response.
-/

public section

namespace OracleComp

universe u

/-- A logging handler transfers the source budget when each step fits the source charge. -/
theorem isChargeBound_writerT_run_simulateQ
    {ι ι' : Type*} {spec : OracleSpec.{_, u} ι} {spec' : OracleSpec.{_, u} ι'}
    {α L : Type u} [EmptyCollection L] [Append L]
    {ω : Type*} [AddMonoid ω] [Preorder ω] [AddLeftMono ω] [AddRightMono ω]
    {impl : QueryImpl spec (WriterT L (OracleComp spec'))} {c : ι → ω} {d : ι' → ω}
    (hstep : ∀ t, (impl t).run.IsChargeBound d (c t))
    {oa : OracleComp spec α} {W : ω} (h : oa.IsChargeBound c W) :
    (simulateQ impl oa).run.IsChargeBound d W := by
  rw [← PFunctor.FreeM.isChargeBound_map_iff' Prod.fst, simulateQ]
  let erase := WriterT.eraseHom (m := OracleComp spec') (∅ : L) (· ++ ·)
  change (erase (PFunctor.FreeM.liftM impl oa)).IsChargeBound d W
  rw [PFunctor.FreeM.liftM_natural]
  exact PFunctor.FreeM.IsChargeBound.liftM _ (fun t =>
    (PFunctor.FreeM.isChargeBound_map_iff' Prod.fst _).2 (hstep t)) h

end OracleComp
