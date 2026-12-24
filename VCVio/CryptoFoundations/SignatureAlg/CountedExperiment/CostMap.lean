/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import VCVio.CryptoFoundations.SignatureAlg.CountedExperiment
public import ToMathlib.Control.WriterT.Map

/-!
# Homomorphic observations of counted signature experiments

An additive homomorphism transforms the declared event costs and their accumulated total while
preserving the returned candidate, signing log and verification result.
-/

public section

open OracleComp OracleSpec

universe idx

namespace SignatureAlg.SigningView

variable {ι : Type idx} {spec : OracleSpec ι}
variable {Request PK SK Sig Reply C D : Type} [AddMonoid C] [AddMonoid D]

private theorem withAddCost_mapCost (f : C →+ D) (cost : spec.Domain → C) (input : spec.Domain) :
    AddWriterT.mapCostHom f ((QueryImpl.id' spec).withAddCost cost input) =
      (QueryImpl.id' spec).withAddCost (fun query => f (cost query)) input := by
  apply WriterT.ext
  simp [QueryImpl.withAddCost_apply, AddWriterT.mapCostHom, WriterT.mapOutputHom,
    AddWriterT.addTell, Functor.map_map]

private theorem costed_mapCost (f : C →+ D) (policy : Event spec Request → C)
    (phase : Phase) {α : Type} (body : OracleComp spec α) :
    AddWriterT.mapCostHom f (costed policy phase body) =
      costed (fun event => f (policy event)) phase body := by
  rw [costed, simulateQ_natural]
  exact congrArg (simulateQ · body) (QueryImpl.ext (withAddCost_mapCost f _))

private theorem mapCost_addTell (f : C →+ D) (cost : C) :
    AddWriterT.mapCostHom f (AddWriterT.addTell cost : CostM spec C PUnit) =
      AddWriterT.addTell (f cost) := by
  apply WriterT.ext
  simp [AddWriterT.mapCostHom, WriterT.mapOutputHom, AddWriterT.addTell]

private def mapPhaseCost (f : C →+ D) :
    LoggedCostM spec Request Reply C →ᵐ LoggedCostM spec Request Reply D :=
  WriterT.mapBaseAppendHom (AddWriterT.mapCostHom f)

private theorem countedSigningOracle_mapCost (f : C →+ D) (policy : Event spec Request → C)
    (view : SignatureAlg.SigningView (OracleComp spec) Request PK SK Sig Reply)
    (pk : PK) (sk : SK) (request : Request) :
    mapPhaseCost f (countedSigningOracle policy view pk sk request) =
      countedSigningOracle (fun event => f (policy event)) view pk sk request := by
  apply WriterT.ext
  simp only [mapPhaseCost, WriterT.run_mapBaseAppendHom, countedSigningOracle_run,
    MonadHom.mmap_bind, MonadHom.mmap_pure, mapCost_addTell, costed_mapCost]

private theorem countedHandler_mapCost (f : C →+ D) (policy : Event spec Request → C)
    (view : SignatureAlg.SigningView (OracleComp spec) Request PK SK Sig Reply)
    (pk : PK) (sk : SK) (input : (spec + (Request →ₒ Reply)).Domain) :
    mapPhaseCost f (countedHandler policy view pk sk input) =
      countedHandler (fun event => f (policy event)) view pk sk input := by
  cases input with
  | inl input =>
    apply WriterT.ext
    simp only [countedHandler, countedHandlerUsing, QueryImpl.add_apply_inl,
      QueryImpl.liftTarget_apply, mapPhaseCost, WriterT.run_mapBaseAppendHom,
      WriterT.run_monadLift', MonadHom.mmap_map]
    exact congrArg ((·, ∅) <$> ·) (withAddCost_mapCost f _ input)
  | inr request => exact countedSigningOracle_mapCost f policy view pk sk request

private theorem countedPhase_mapCost (f : C →+ D) (policy : Event spec Request → C)
    (view : SignatureAlg.SigningView (OracleComp spec) Request PK SK Sig Reply)
    (pk : PK) (sk : SK) {α : Type} (body : OracleComp (spec + (Request →ₒ Reply)) α) :
    AddWriterT.mapCostHom f (countedPhase policy view pk sk body) =
      countedPhase (fun event => f (policy event)) view pk sk body := by
  have natural := simulateQ_natural (countedHandler policy view pk sk) (mapPhaseCost f) body
  simp only [countedHandler_mapCost] at natural
  exact congrArg WriterT.run natural

/-- An additive observation maps accumulated costs and retains the complete experiment. -/
theorem countedExperiment_mapCost (f : C →+ D) (policy : Event spec Request → C)
    (view : SignatureAlg.SigningView (OracleComp spec) Request PK SK Sig Reply)
    (adv : PK → OracleComp (spec + (Request →ₒ Reply)) (Request × Sig)) :
    (fun observed => ({ toOutcome := observed.toOutcome, cost := f observed.cost } :
      Observation Request Sig Reply D)) <$> countedExperiment policy view adv =
        countedExperiment (fun event => f (policy event)) view adv := by
  have body : AddWriterT.mapCostHom f (do
        let (pk, sk) ← costed policy .keygen view.keygen
        countedAfterKeygen policy view pk sk adv) = (do
        let (pk, sk) ← costed (fun event => f (policy event)) .keygen view.keygen
        countedAfterKeygen (fun event => f (policy event)) view pk sk adv) := by
    simp only [countedAfterKeygen, MonadHom.mmap_bind, MonadHom.mmap_pure, costed_mapCost,
      countedPhase_mapCost]
  simp only [countedExperiment, ← body, AddWriterT.runAdd_mapCostHom, Functor.map_map, Prod.map,
    id_eq]

end SignatureAlg.SigningView
