/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Proof.ShareGame
public import HashSig.SLHDSA.SHAKE128s.Quantum.HiddenRelease
import HashSig.SLHDSA.SHAKE128s.Proof.ShareBlindFacts
import HashSig.SLHDSA.SHAKE128s.Proof.ShareUntilBad
import all HashSig.SLHDSA.SHAKE128s.Quantum.HiddenRelease

/-!
# The full and open canonical SHAKE tables

A fixed base table supplies the answers outside the canonical overlay. The reference
overlays only the entries available at the current signing ledger. The full table and
reference agree away from correctly guessed unavailable cells. Redrawing one unavailable
cell preserves the reference table. Signing first reads the digest and advances the ledger.
If the cell remains unavailable at that ledger, the assembled signature also agrees.
-/

public section

namespace SLHDSA.SHAKE128s.CanonicalOverlay

open CanonicalGraph ShareGame

/-- The reference table at the current ledger, falling back to one fixed base table. -/
noncomputable def reference (setup : Setup) (served : List HashOutput)
    (base : Bytes → HashOutput) (input : Bytes) : HashOutput :=
  (openAt setup served input).getD (base input)

/-- The table that installs all the graph's canonical entries over the fixed base table. -/
noncomputable def full (setup : Setup)
    (base : Bytes → HashOutput) (input : Bytes) : HashOutput :=
  (setup.warm input).getD (base input)

/-- Locate a single-child input and recover the child value carried in its payload. -/
noncomputable def locateGuess (publicSeed : Digest) (input : Bytes) : Option (Node × Digest) := by
  classical
  exact (GraphStakes.locate publicSeed input).bind fun node =>
    if h : ∃ value, GraphStakes.inputOf publicSeed node value = input then
      some (node.child, h.choose)
    else none

/-- The locator recovers both the staked cell and the payload from a candidate input. -/
theorem locateGuess_inputOf (publicSeed : Digest) (node : GraphStakes.SensitiveNode)
    (value : Digest) :
    locateGuess publicSeed (GraphStakes.inputOf publicSeed node value) =
      some (node.child, value) := by
  classical
  unfold locateGuess
  rw [GraphStakes.locate_inputOf]
  simp only [Option.bind_some]
  have h : ∃ guess, GraphStakes.inputOf publicSeed node guess =
      GraphStakes.inputOf publicSeed node value := ⟨value, rfl⟩
  rw [dite_eq_left h, (GraphStakes.inputOf_inj publicSeed h.choose_spec).2]

/-- The coordinates available after serving the ledger's digests. -/
noncomputable def opened (setup : Setup) (served : List HashOutput) : Finset Node := by
  classical
  exact Finset.univ.filter (available setup served)

/-- Release membership is precisely canonical availability. -/
@[simp]
theorem mem_opened (setup : Setup) (served : List HashOutput) (i : Node) :
    i ∈ opened setup served ↔ available setup served i := by
  classical
  simp [opened]

/-- Disagreeing table answers identify a single unavailable graph cell and a correct guess. -/
theorem unopenedMatch_of_reference_ne_full (setup : Setup) (served : List HashOutput)
    (base : Bytes → HashOutput) (input : Bytes)
    (hne : reference setup served base input ≠ full setup base input) :
    HiddenRelease.UnopenedMatch (opened setup served) setup.table.1
      (locateGuess setup.publicSeed input) := by
  classical
  have hsens : Sens setup served input := by
    cases hOpen : openAt setup served input with
    | some answer =>
      exact False.elim (hne (by
        simp [reference, full, hOpen, ShareUntilBad.openAt_le_warm _ _ _ _ hOpen]))
    | none =>
      cases hFull : setup.warm input with
      | none => exact False.elim (hne (by simp [reference, full, hOpen, hFull]))
      | some answer => exact ShareUntilBad.sens_of_closed _ _ _ _ hFull hOpen
  rcases hsens with ⟨node, hUnopened, hInput⟩
  refine ⟨node.child, setup.table.1 node.child, ?_, ?_, rfl⟩
  · change GraphStakes.inputOf setup.publicSeed node (setup.table.1 node.child) = input at hInput
    rw [← hInput, locateGuess_inputOf]
  · exact fun h => hUnopened ((mem_opened _ _ _).mp h)

/-- Replace one graph coordinate with all other oracle data held fixed. -/
noncomputable def redraw (setup : Setup) (i : Node) (value : Digest) : Setup := by
  classical
  exact ShareBlindFacts.setupOf setup.publicSeed
    (Function.update setup.table.1 i value) (setup.prf, setup.table.2)

/-- For a setup indexed by its graph table, redraw is a single function update. -/
theorem redraw_mk (prf publicSeed : Digest) (cells : Cells) (padding : Padding)
    (i : Node) (value : Digest) :
    redraw ⟨prf, publicSeed, (cells, padding)⟩ i value =
      ⟨prf, publicSeed, (Function.update cells i value, padding)⟩ := by
  unfold redraw
  rfl

private theorem agreeOff_redraw (setup : Setup) (i : Node) (value : Digest) :
    BlindCharge.AgreeOff i setup.table.1 (redraw setup i value).table.1 := by
  classical
  intro j h
  change setup.table.1 j = (Function.update setup.table.1 i value) j
  rw [Function.update_of_ne h]

/-- Holding all other data fixed, redrawing an unavailable coordinate preserves the public key. -/
theorem pk_redraw (setup : Setup) (served : List HashOutput) (i : Node) (value : Digest)
    (hi : ¬ available setup served i) : (redraw setup i value).pk = setup.pk := by
  have hnot := ShareBlindFacts.not_alwaysAvailable_of_unavailable setup served i hi
  exact (ShareBlindFacts.pk_congr setup.publicSeed i hnot _ _ (setup.prf, setup.table.2)
    (agreeOff_redraw setup i value)).symm

/-- An unavailable coordinate cannot change the availability test at any ledger. -/
theorem available_redraw (setup : Setup) (served : List HashOutput) (i : Node) (value : Digest)
    (hi : ¬ available setup served i) :
    available (redraw setup i value) = available setup := by
  have hnot := ShareBlindFacts.not_alwaysAvailable_of_unavailable setup served i hi
  exact (ShareBlindFacts.available_congr setup.publicSeed _ _ (setup.prf, setup.table.2)
    (ShareBlindFacts.agree_alwaysAvailable i hnot _ _ (agreeOff_redraw setup i value))).symm

/-- Replacing a cell's value preserves that cell's own release status on every ledger. -/
theorem opened_redraw_self (setup : Setup) (served : List HashOutput) (i : Node) (value : Digest) :
    i ∈ opened (redraw setup i value) served ↔ i ∈ opened setup served := by
  classical
  simp only [mem_opened]
  by_cases halways : AlwaysAvailable i
  · exact iff_of_true
      (available_of_alwaysAvailable _ _ (ShareCells.revealedOf_le _) halways)
      (available_of_alwaysAvailable _ _ (ShareCells.revealedOf_le _) halways)
  · have h : available setup = available (redraw setup i value) :=
      ShareBlindFacts.available_congr setup.publicSeed _ _ (setup.prf, setup.table.2)
        (ShareBlindFacts.agree_alwaysAvailable i halways _ _ (agreeOff_redraw setup i value))
    rw [← h]

/-- The open reference oracle is identical on every input after redrawing an unavailable cell. -/
theorem reference_redraw (setup : Setup) (served : List HashOutput)
    (base : Bytes → HashOutput) (i : Node) (value : Digest)
    (hi : ¬ available setup served i) :
    reference (redraw setup i value) served base = reference setup served base := by
  have h := ShareBlindFacts.openAt_congr setup.publicSeed i _ _ (setup.prf, setup.table.2)
    (agreeOff_redraw setup i value) served hi
  change openAt setup served = openAt (redraw setup i value) served at h
  funext input
  unfold reference
  rw [← h]

/-- Both overlays answer the signing digest from the common base table. -/
theorem signingDigest (setup : Setup) (hgood : setup.Good) (served : List HashOutput)
    (base : Bytes → HashOutput) (randomizer : Digest) (framed : Bytes) :
    let input := Hashing.messageInput randomizer setup.pk framed
    reference setup served base input = base input ∧ full setup base input = base input := by
  dsimp only
  simp [reference, full, ShareUntilBad.openAt_messageInput setup hgood served randomizer framed,
    ShareUntilBad.warm_messageInput setup hgood randomizer framed]

/-- If a signed digest still leaves the coordinate unavailable, the assembled signature is
independent of its value. -/
theorem cellSig_redraw (setup : Setup) (served : List HashOutput)
    (i : Node) (value randomizer : Digest) (digest : HashOutput) (hserved : digest ∈ served)
    (hi : ¬ available setup served i) :
    ShareSigner.cellSig (redraw setup i value).warm (redraw setup i value).sk randomizer digest =
      ShareSigner.cellSig setup.warm setup.sk randomizer digest := by
  have hagree := agreeOff_redraw setup i value
  symm
  refine ShareSignCongr.cellSig_congr setup.publicSeed setup.prf setup.prf
    setup.table (redraw setup i value).table (disclosed served) (fun node hnode => ?_)
    randomizer digest (fun tree => ?_)
  · exact hagree node fun heq => hi (heq ▸ hnode)
  · simp only [disclosed, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨digest, hserved, rfl, tree, Fin.ext rfl⟩

/-! ## A signing request at fixed memo answers -/

/-- Frame a valid request, take its memoized randomizer and read its message digest. -/
def drawSigningDigest (table : Bytes → HashOutput) (pk : PublicKey)
    (memo : Bytes → Digest) (request : Message) : Option (Digest × HashOutput) :=
  request.frame.map fun frame =>
    let randomizer := memo frame
    (randomizer, table (Hashing.messageInput randomizer pk frame))

/-- The full and reference oracles draw the same signing digest on a good setup. -/
theorem drawSigningDigest_reference_eq_full (setup : Setup) (hgood : setup.Good)
    (served : List HashOutput) (base : Bytes → HashOutput) (memo : Bytes → Digest)
    (request : Message) :
    drawSigningDigest (reference setup served base) setup.pk memo request =
      drawSigningDigest (full setup base) setup.pk memo request := by
  unfold drawSigningDigest
  cases hframe : request.frame with
  | none => rfl
  | some frame =>
    have h := signingDigest setup hgood served base (memo frame) frame
    simp only [Option.map_some, h.1, h.2]

/-- A valid signing request extends the served ledger before its response is assembled. -/
def serveSigningDigest (served : List HashOutput) (draw : Option (Digest × HashOutput)) :
    List HashOutput :=
  draw.elim served fun pair => served ++ [pair.2]

/-- Assemble an optional signing response from its already drawn randomizer and digest. -/
noncomputable def assembleSignature (setup : Setup) (draw : Option (Digest × HashOutput)) :
    Option Bytes :=
  draw.map fun pair => (ShareSigner.cellSig setup.warm setup.sk pair.1 pair.2).toBytes

/-- A digest that leaves a coordinate unavailable determines the same signature after
redrawing that coordinate. -/
theorem assembleSignature_redraw (setup : Setup) (served : List HashOutput)
    (i : Node) (value : Digest) (draw : Option (Digest × HashOutput))
    (h : ¬ available setup (serveSigningDigest served draw) i) :
    assembleSignature (redraw setup i value) draw = assembleSignature setup draw := by
  cases draw with
  | none => simp only [assembleSignature, Option.map_none]
  | some d =>
    simp only [assembleSignature, Option.map_some]
    rw [cellSig_redraw setup (serveSigningDigest served (some d)) i value d.1 d.2
      (by simp [serveSigningDigest]) h]

/-- One framed signing request with its returned bytes and updated served ledger. -/
noncomputable def signingStep (setup : Setup) (served : List HashOutput)
    (table : Bytes → HashOutput) (memo : Bytes → Digest) (request : Message) :
    Option Bytes × List HashOutput :=
  let draw := drawSigningDigest table setup.pk memo request
  (assembleSignature setup draw, serveSigningDigest served draw)

/-- Honest signing has the same local transition in the full and reference oracles. -/
theorem signingStep_reference_eq_full (setup : Setup) (hgood : setup.Good)
    (served : List HashOutput) (base : Bytes → HashOutput) (memo : Bytes → Digest)
    (request : Message) :
    signingStep setup served (reference setup served base) memo request =
      signingStep setup served (full setup base) memo request := by
  unfold signingStep
  rw [drawSigningDigest_reference_eq_full setup hgood]

/-- Run a reference signing request up to the ledger test for one protected coordinate.
The outer `none` parks a branch that releases the coordinate. A retained invalid request
instead has an absent response and leaves the ledger unchanged. -/
noncomputable def signingStepBeforeRelease (setup : Setup) (served : List HashOutput)
    (base : Bytes → HashOutput) (memo : Bytes → Digest) (request : Message) (i : Node) :
    Option (Option Bytes × List HashOutput) := by
  classical
  let draw := drawSigningDigest (reference setup served base) setup.pk memo request
  let next := serveSigningDigest served draw
  exact if available setup next i then
    none
  else
    some (assembleSignature setup draw, next)

open Classical in
/-- The parked signing step retains exactly those responses whose resulting ledger leaves
the coordinate unavailable. -/
theorem signingStepBeforeRelease_eq (setup : Setup) (served : List HashOutput)
    (base : Bytes → HashOutput) (memo : Bytes → Digest) (request : Message) (i : Node) :
    signingStepBeforeRelease setup served base memo request i =
      let next := signingStep setup served (reference setup served base) memo request
      if available setup next.2 i then none else some next := by
  unfold signingStepBeforeRelease signingStep
  rfl

/-- Redrawing an initially unavailable coordinate preserves the release decision and every
retained signature and ledger. The branch reaching the release test has read only the same
digest in either reference run. -/
theorem signingStepBeforeRelease_redraw (setup : Setup) (served : List HashOutput)
    (base : Bytes → HashOutput) (memo : Bytes → Digest) (request : Message) (i : Node)
    (value : Digest) (hi : ¬ available setup served i) :
    signingStepBeforeRelease (redraw setup i value) served base memo request i =
      signingStepBeforeRelease setup served base memo request i := by
  classical
  unfold signingStepBeforeRelease
  simp only [reference_redraw setup served base i value hi, pk_redraw setup served i value hi,
    available_redraw setup served i value hi]
  split_ifs with hnext
  · rfl
  · rw [assembleSignature_redraw setup served i value _ hnext]

end SLHDSA.SHAKE128s.CanonicalOverlay
