/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import VCVio.OracleComp.SimSemantics.QueryImpl.Relabel
public import VCVio.CryptoFoundations.SignatureAlg.CountedExperiment.Realization

/-!
# Answer representations of counted signature experiments

Queries retain their inputs while their dependent answers are read through an equivalence.
A pointwise policy square preserves the complete candidate, raw replies, verification and
ordered cost. Requests, signatures and signing replies remain separate types.
-/

public section

universe idx

open OracleComp OracleSpec SignatureAlg SignatureAlg.SigningView

namespace SignatureAlg.SigningView

variable {ι : Type idx} {R S : OracleSpec.{idx, 0} ι}
variable {Request PK SK Sig Reply C : Type} [AddMonoid C]

/-- An execution event at the same input and phase in the target answer representation. -/
@[expose] def relabelEvent : Event R Request → Event S Request
  | .ambient phase input => .ambient phase input
  | .signingAttempt request => .signingAttempt request

/-- Signing requests and their reply carrier are unchanged by ambient answer conversion. -/
@[expose] def relabelSigningAnswers (e : ∀ input, R input ≃ S input) :
    ∀ input, (R + (Request →ₒ Reply)).Range input ≃ (S + (Request →ₒ Reply)).Range input
  | .inl input => e input
  | .inr _ => Equiv.refl _

/-- Interpret the same view's component programs through the answer conversion. -/
@[expose] def relabelView (e : ∀ input, R input ≃ S input)
    (view : SigningView (OracleComp R) Request PK SK Sig Reply) :
    SigningView (OracleComp S) Request PK SK Sig Reply where
  keygen := simulateQ (QueryImpl.relabel e) view.keygen
  sign pk sk request := simulateQ (QueryImpl.relabel e) (view.sign pk sk request)
  verify pk request signature := simulateQ (QueryImpl.relabel e) (view.verify pk request signature)
  readback := view.readback

/-- The same signing-enabled main program reads converted ambient answers. -/
@[expose] def relabelMain (e : ∀ input, R input ≃ S input)
    (main : PK → OracleComp (R + (Request →ₒ Reply)) (Request × Sig)) :
    PK → OracleComp (S + (Request →ₒ Reply)) (Request × Sig) :=
  fun pk => simulateQ (QueryImpl.relabel (relabelSigningAnswers e)) (main pk)

/-- The view's actual reply readback is unchanged. -/
theorem imageView_readback (e : ∀ input, R input ≃ S input)
    (view : SigningView (OracleComp R) Request PK SK Sig Reply) (reply : Reply) :
    (relabelView e view).readback reply = view.readback reply := rfl

/-- Answer conversion preserves the complete counted experiment under the actual policy square. -/
theorem countedExperiment_relabel (e : ∀ input, R input ≃ S input)
    (policyR : Event R Request → C) (policyS : Event S Request → C)
    (view : SigningView (OracleComp R) Request PK SK Sig Reply)
    (main : PK → OracleComp (R + (Request →ₒ Reply)) (Request × Sig))
    (diagram : ∀ event, policyR event = policyS (relabelEvent event)) :
    simulateQ (QueryImpl.relabel e) (countedExperiment policyR view main) =
      countedExperiment policyS (relabelView e view) (relabelMain e main) := by
  have hmain : (QueryImpl.relabel e).addLift (QueryImpl.id' (Request →ₒ Reply)) =
      QueryImpl.relabel (relabelSigningAnswers (Request := Request) (Reply := Reply) e) := by
    ext (input | request) : 1 <;>
      simp only [QueryImpl.addLift_def, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr,
        QueryImpl.liftTarget_apply, QueryImpl.relabel_apply, QueryImpl.id'_apply,
        relabelSigningAnswers, Equiv.refl_symm, liftM_map] <;> rfl
  rw [countedExperiment_realize (QueryImpl.relabel e) policyR policyS view (relabelView e view) id
    (fun phase input => by
      rw [QueryImpl.relabel_apply, diagram (.ambient phase input)]
      apply WriterT.ext
      simp [costed, QueryImpl.withAddCost_apply, relabelEvent, AddWriterT.addTell,
        Functor.map_map])
    (fun request => diagram (.signingAttempt request)) (by simp [relabelView])
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) main, hmain]
  rfl

end SignatureAlg.SigningView
