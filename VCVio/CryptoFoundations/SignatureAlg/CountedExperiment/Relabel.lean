/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import VCVio.OracleComp.SimSemantics.QueryImpl.Relabel
public import VCVio.CryptoFoundations.SignatureAlg.CountedExperiment.Realization

/-!
# Changing the answer types of a counted experiment

Given equivalences `e : ∀ input, R input ≃ S input`, the handler `QueryImpl.relabel e` answers a
query to `R` by making the query with the same input to `S` and applying `(e input).symm` to the
answer. Each oracle answer type is thus replaced by an equivalent one. This file applies
`QueryImpl.relabel e` to the algorithms and the adversary of a counted experiment. If the two cost
policies agree, `policyR event = policyS (relabelEvent event)` for every event, the relabelled
counted experiment has the same candidate, signing replies, verification result and cost, in
order. Requests, signatures and signing replies keep their types.

## Main definitions

* `SignatureAlg.SigningView.relabelEvent`: the event over `S` with the same phase and input, or
  the same signing request.
* `SignatureAlg.SigningView.relabelView`: the view whose algorithms run through
  `QueryImpl.relabel e`.
* `SignatureAlg.SigningView.relabelMain`: the adversary whose ambient queries run through
  `QueryImpl.relabel e`.

## Main statements

* `SignatureAlg.SigningView.countedExperiment_relabel`: applying `QueryImpl.relabel e` to the
  counted experiment over `R` gives the counted experiment over `S` of the relabelled view and
  adversary.
-/

public section

universe idx

open OracleComp OracleSpec SignatureAlg SignatureAlg.SigningView

namespace SignatureAlg.SigningView

variable {ι : Type idx} {R S : OracleSpec.{idx, 0} ι}
variable {Request PK SK Sig Reply C : Type} [AddMonoid C]

/-- The event over `S` with the same phase and input, or the same signing request. -/
@[expose] def relabelEvent : Event R Request → Event S Request
  | .ambient phase input => .ambient phase input
  | .signingAttempt request => .signingAttempt request

/-- The answer equivalence for a client: `e` on the ambient queries, and the identity on the
signing queries, whose requests and replies keep their types. -/
@[expose] def relabelSigningAnswers (e : ∀ input, R input ≃ S input) :
    ∀ input, (R + (Request →ₒ Reply)).Range input ≃ (S + (Request →ₒ Reply)).Range input
  | .inl input => e input
  | .inr _ => Equiv.refl _

/-- The view over `S` whose key generation, signing and verification are those of `view` run
through `QueryImpl.relabel e`. The readback is unchanged. -/
@[expose] def relabelView (e : ∀ input, R input ≃ S input)
    (view : SigningView (OracleComp R) Request PK SK Sig Reply) :
    SigningView (OracleComp S) Request PK SK Sig Reply where
  keygen := simulateQ (QueryImpl.relabel e) view.keygen
  sign pk sk request := simulateQ (QueryImpl.relabel e) (view.sign pk sk request)
  verify pk request signature := simulateQ (QueryImpl.relabel e) (view.verify pk request signature)
  readback := view.readback

/-- The adversary over `S` with a signing oracle: `main` run through `QueryImpl.relabel`, with
the ambient answers converted by `e` and the signing queries unchanged. -/
@[expose] def relabelMain (e : ∀ input, R input ≃ S input)
    (main : PK → OracleComp (R + (Request →ₒ Reply)) (Request × Sig)) :
    PK → OracleComp (S + (Request →ₒ Reply)) (Request × Sig) :=
  fun pk => simulateQ (QueryImpl.relabel (relabelSigningAnswers e)) (main pk)

/-- `relabelView e view` has the same readback as `view`. -/
theorem imageView_readback (e : ∀ input, R input ≃ S input)
    (view : SigningView (OracleComp R) Request PK SK Sig Reply) (reply : Reply) :
    (relabelView e view).readback reply = view.readback reply := rfl

/-- If `policyR event = policyS (relabelEvent event)` for every event, applying
`QueryImpl.relabel e` to the counted experiment of `view` against `main` gives the counted
experiment of `relabelView e view` against `relabelMain e main`: the same candidate, signing
replies, verification result and cost. -/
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
