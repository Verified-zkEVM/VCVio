/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import HashSig.GXMSS.Interval.Filler.Basic
public import HashSig.GXMSS.Interval.Scheme
public import HashSig.GXMSS.Security.Interval.Auxiliary.MerkleWitnesses
public import VCVio.CryptoFoundations.SyncSignatureAlg.Unforgeability

/-!
# The filler preimage in a forgery at an inactive epoch

`extractFillerOpening` reads a result of the unforgeability experiment of the interval scheme. If
the forgery is strongly valid, sits at an inactive epoch, and its opening reaches the filler at
the frontier node of that epoch, it returns the node as a target of the given family together
with the input the opening hashes to the filler there (`extractFillerOpening_sound`).
`openingEvent` says that this happens.
-/

public section

namespace GXMSS.Interval.Filler

open GXMSS.IntervalMerkle GXMSS.Interval.MerkleWitnesses SyncSignatureAlg

variable {PP T X H M R : Type} {h w v : ℕ}

/-- The frontier node of an inactive epoch as a target of family `f`, with a preimage of the kind
that family hashes; `none` when the node or the preimage belongs to the other family. -/
@[expose] def familyOpening (f : Family) (I : Interval h) (e : Fin (2 ^ h))
    (he : ¬ Epoch.IsActive I e) (raw : (Fin v → H) ⊕ (H × H)) :
    Option (Target f I × Input f H v) :=
  match f, raw with
  | .endpointVector, .inl vector =>
    if hf : HasFamily .endpointVector (frontierOf I e he) then
      some (⟨frontierOf I e he, hf⟩, vector) else none
  | .childPair, .inr pair =>
    if hf : HasFamily .childPair (frontierOf I e he) then
      some (⟨frontierOf I e he, hf⟩, pair) else none
  | _, _ => none

/-- A preimage of the filler packaged by `familyOpening` hashes to the filler under the target's
tweak and the family's embedding. -/
theorem familyOpening_sound (P : HashInstance PP T X H h w v) (I : Interval h) (pp : PP)
    (fillers : Fillers I H) (f : Family) (e : Fin (2 ^ h)) (he : ¬ Epoch.IsActive I e)
    (raw : (Fin v → H) ⊕ (H × H)) (n : Target f I) (input : Input f H v)
    (hp : IsFrontierPreimage P I pp fillers e he raw)
    (hr : familyOpening f I e he raw = some (n, input)) :
    P.thf.eval pp (tweak P n) (embed P f input) = fillers n.val := by
  cases f <;> cases raw <;> simp only [familyOpening] at hr <;> try contradiction
  all_goals
    split at hr
    · cases Option.some.inj hr
      obtain ⟨hz, hhash⟩ := hp
      convert hhash using 1
      simp [tweak, address, embed, frontierOf, HashInstance.leafHash, HashInstance.nodeHash, hz]
      rfl
    · simp at hr

variable [SampleableType H] [SampleableType R] [DecidableEq H] [DecidableEq M]
  [DecidableEq (GXMSS.Signature R H h v)]
  (P : HashInstance PP T X H h w v) (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
  (K : ℕ) (I : Interval h) (f : Family) (pp : PP) (fillers : Fillers I H)

/-- From a strongly valid forgery at an inactive epoch whose opening reaches the filler at the
frontier node: that node as a target of family `f`, and the family's input that the opening
hashes there. -/
@[expose] noncomputable def extractFillerOpening
    (out : ExperimentResult (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M (GXMSS.Signature R H h v)) :
    Option (Target f I × Input f H v) :=
  let (_, (e, msg, sig), _) := out
  if strongValid (intervalScheme P enc K I) out then
    if he : ¬ Epoch.IsActive I e then
      match enc.encode pp msg sig.randomizer e with
      | none => none
      | some word =>
        (openingFrontierPreimage P I pp fillers e he
          (fun i => P.chain pp e i (word i) (2 ^ w - 1 - (word i).val) (sig.ots i))
          sig.path).bind (familyOpening f I e he)
    else none
  else none

/-- The input returned by `extractFillerOpening` hashes to the filler of the returned target. -/
theorem extractFillerOpening_sound
    (out : ExperimentResult (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M (GXMSS.Signature R H h v))
    (n : Target f I) (input : Input f H v)
    (hr : extractFillerOpening P enc K I f pp fillers out = some (n, input)) :
    P.thf.eval pp (tweak P n) (embed P f input) = fillers n.val := by
  obtain ⟨pk, ⟨e, msg, sig⟩, history⟩ := out
  dsimp only [extractFillerOpening] at hr
  split at hr
  · split at hr
    next he =>
      split at hr
      · simp at hr
      · obtain ⟨raw, hraw, hfamily⟩ := Option.bind_eq_some_iff.mp hr
        exact familyOpening_sound P I pp fillers f e he raw n input
          (openingFrontierPreimage_sound P I pp fillers e he _ sig.path raw hraw) hfamily
    next => simp at hr
  · simp at hr

/-- A forgery exhibits a preimage of the filler of a target of family `f`. -/
@[expose] noncomputable def openingEvent
    (out : ExperimentResult (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M (GXMSS.Signature R H h v)) :
    Bool :=
  (extractFillerOpening P enc K I f pp fillers out).isSome

/-- The full interval has no target, so nothing is extracted. -/
@[simp] theorem extractFillerOpening_full (fillers : Fillers (Interval.full h) H)
    (out : ExperimentResult (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M (GXMSS.Signature R H h v)) :
    extractFillerOpening P enc K (Interval.full h) f pp fillers out = none :=
  Option.eq_none_iff_forall_ne_some.mpr fun result _ => isEmptyElim result.1

@[simp] theorem openingEvent_full (fillers : Fillers (Interval.full h) H)
    (out : ExperimentResult (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M (GXMSS.Signature R H h v)) :
    openingEvent P enc K (Interval.full h) f pp fillers out = false := by
  simp [openingEvent]

end GXMSS.Interval.Filler
