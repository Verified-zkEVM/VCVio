/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Tables.Overlay
public import HashSig.SLHDSA.SHAKE128s.Quantum.Digests.ForsCoverage
public import HashSig.SLHDSA.SHAKE128s.Proof.CanonicalTarget
import HashSig.SLHDSA.SHAKE128s.Proof.KeygenUniform

/-!
# Targets at available structural parents

A byte string that parses as the input of a structural parent is given that parent's graph cell
as a target, provided the parent is available at the signing ledger
(`availableParentTarget`). The selector looks at the parent only, not at the child values the
input carries, so it covers honest and deviating inputs alike and depends on the graph only
through available cells (`availableParentTarget_redraw`); redrawing an unavailable parent
changes only the targets of the inputs parsed at it (`availableParentTarget_redraw_of_parse`).
Targets only appear along a growing ledger (`availableParentTarget_mono`). Message-digest inputs on
a publicly separated setup have no target (`availableParentTarget_messageInput`).

On the bit representation of hash outputs a target digest becomes the fibre of truncation
(`targetFiber`), a set of density `2⁻¹ ^ 128` (`card_targetFiber_div`).
-/

public section

namespace SLHDSA.SHAKE128s.CanonicalOverlay

open CanonicalGraph ForsCoverage

/-- The output of a parsed structural parent, provided it is available in the current ledger.
The reference selects the target without inspecting the graph's child labels. -/
noncomputable def availableParentTarget (setup : Setup) (served : List HashOutput)
    (input : Bytes) : Option Digest := by
  classical
  exact (parseInput setup.publicSeed input).bind fun parsed =>
    if available setup served (.structural parsed.parent)
    then some (setup.table.1 (.structural parsed.parent))
    else none

/-- A target is the cell of an available parent of the parsed input. -/
theorem availableParentTarget_eq_some_iff (setup : Setup) (served : List HashOutput)
    (input : Bytes) (t : Digest) :
    availableParentTarget setup served input = some t ↔
      ∃ parsed, parseInput setup.publicSeed input = some parsed ∧
        available setup served (.structural parsed.parent) ∧
        setup.table.1 (.structural parsed.parent) = t := by
  classical
  unfold availableParentTarget
  cases parseInput setup.publicSeed input with
  | none => simp
  | some parsed =>
    by_cases h : available setup served (.structural parsed.parent) <;> simp [h]

/-- An unavailable coordinate can be redrawn while preserving the available-parent target map. -/
theorem availableParentTarget_redraw (setup : Setup) (served : List HashOutput)
    (i : Node) (value : Digest) (hi : ¬ available setup served i) :
    availableParentTarget (redraw setup i value) served = availableParentTarget setup served := by
  classical
  funext input
  unfold availableParentTarget
  have seed : (redraw setup i value).publicSeed = setup.publicSeed := rfl
  rw [seed]
  cases parseInput setup.publicSeed input with
  | none => simp only [Option.bind_none]
  | some p =>
      simp only [Option.bind_some, available_redraw setup served i value hi]
      by_cases havail : available setup served (.structural p.parent)
      · have hne : Node.structural p.parent ≠ i := fun eq => hi (eq ▸ havail)
        simp only [ite_eq_left havail, redraw, Function.update_of_ne hne]
      · simp only [ite_eq_right havail]

open Classical in
/-- Redrawing an unavailable structural cell changes the target of a parsed input only if the
input parses at that cell, where it becomes the redrawn value when the cell is available. -/
theorem availableParentTarget_redraw_of_parse (setup : Setup) (served served' : List HashOutput)
    (b : StructuralNode) (v : Digest) (hb : ¬ available setup served (.structural b))
    {input : Bytes} {parsed : ParsedInput}
    (hparse : parseInput setup.publicSeed input = some parsed) :
    availableParentTarget (redraw setup (.structural b) v) served' input =
      if parsed.parent = b then
        (if available setup served' (.structural b) then some v else none)
      else availableParentTarget setup served' input := by
  classical
  have havail := available_redraw setup served _ v hb
  have seed : (redraw setup (.structural b) v).publicSeed = setup.publicSeed := rfl
  refine Option.ext fun t => ?_
  simp only [availableParentTarget_eq_some_iff, seed, hparse, Option.some.injEq,
    exists_eq_left', havail]
  by_cases hp : parsed.parent = b
  · subst hp
    simp [redraw]
  · have hne : Node.structural parsed.parent ≠ .structural b := fun h => hp (Node.structural.inj h)
    simp [hp, redraw, availableParentTarget_eq_some_iff, hparse]

/-- A target present at a ledger persists, with the same value, at every larger ledger. -/
theorem availableParentTarget_mono (setup : Setup) {served served' : List HashOutput}
    (hsub : ∀ d ∈ served, d ∈ served') (input : Bytes) (t : Digest)
    (h : availableParentTarget setup served input = some t) :
    availableParentTarget setup served' input = some t := by
  obtain ⟨parsed, hparse, havail, rfl⟩ :=
    (availableParentTarget_eq_some_iff setup served input t).1 h
  exact (availableParentTarget_eq_some_iff setup served' input _).2
    ⟨parsed, hparse, CanonicalAvailability.available_mono _ hsub _ havail, rfl⟩

/-- A deviating structural input at an available parent is covered with its canonical target. -/
theorem availableParentTarget_eq_of_canonicalTarget_some (setup : Setup)
    (served : List HashOutput) {input : Bytes} {target : Digest} {p : ParsedInput}
    (parse : parseInput setup.publicSeed input = some p)
    (hit : CanonicalTarget.canonicalTarget setup.publicSeed setup.table.1 input = some target)
    (havail : available setup served (.structural p.parent)) :
    availableParentTarget setup served input = some target := by
  classical
  simp only [CanonicalTarget.canonicalTarget, parse] at hit
  split at hit
  · contradiction
  · simpa only [availableParentTarget, parse, Option.bind_some, ite_eq_left havail] using hit

/-- Message-digest inputs carry no target on a publicly separated setup. -/
theorem availableParentTarget_messageInput (setup : Setup)
    (separated : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    (served : List HashOutput) (nonce : Digest) (frame : Bytes) :
    availableParentTarget setup served (Hashing.messageInput nonce setup.pk frame) = none := by
  cases hparse : parseInput setup.publicSeed (Hashing.messageInput nonce setup.pk frame) with
  | none => simp [availableParentTarget, hparse]
  | some parsed =>
    exact absurd (parseInput_sound hparse).symm
      (HashSeparation.message_tweakable_ne (pk := setup.pk) separated
        (withinBounds_structural parsed.parent))

/-! ## Target fibres in the bit representation -/

/-- The digest that truncation reads from a hash output in bit representation. -/
@[expose]
noncomputable def digestLabel (y : DigestBits) : Digest :=
  Hashing.truncate (bitsEquiv.symm y)

/-- The hash outputs, in bit representation, that truncate to the given digest. -/
@[expose]
noncomputable def targetFiber (p : Digest) : Finset DigestBits :=
  Finset.univ.filter (digestLabel · = p)

/-- Every truncation fibre has density `2⁻¹ ^ 128`. -/
theorem card_targetFiber_div (p : Digest) :
    ((targetFiber p).card : ℝ) / Fintype.card DigestBits = 2⁻¹ ^ 128 := by
  classical
  let e : HashOutput ≃ Digest × BitVec 112 :=
    Equiv.ofBijective _ KeygenUniform.splitOutput_bijective
  have hcard : (targetFiber p).card = Fintype.card (BitVec 112) := by
    rw [targetFiber, ← Fintype.card_subtype]
    refine Fintype.card_congr ((Equiv.subtypeEquiv (p := fun y => digestLabel y = p)
      (q := fun q : Digest × BitVec 112 => q.1 = p) (bitsEquiv.symm.trans e)
      fun y => Iff.rfl).trans ?_)
    exact { toFun := fun q => q.1.2
            invFun := fun r => ⟨(p, r), rfl⟩
            left_inv := fun q => Subtype.ext (Prod.ext q.2.symm rfl)
            right_inv := fun _ => rfl }
  rw [hcard, Fintype.card_bitVec, Fintype.card_pi, Finset.prod_const, Fintype.card_fin,
    Finset.card_univ, Fintype.card_fin]
  norm_num

end SLHDSA.SHAKE128s.CanonicalOverlay
