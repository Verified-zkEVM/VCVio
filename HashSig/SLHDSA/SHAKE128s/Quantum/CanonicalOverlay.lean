/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.CanonicalSignatureReads
public import HashSig.SLHDSA.SHAKE128s.Quantum.HiddenRelease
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

open OracleComp OracleSpec CanonicalGraph CanonicalAvailability

/-- A coordinate is available at the ledger's current signing digests. -/
@[expose] noncomputable def available (setup : Setup) (served : List HashOutput) : Node → Prop :=
  CanonicalAvailability.available setup.table.1 served

open Classical in
private noncomputable def openParents (opened : Node → Prop) : List StructuralNode :=
  Programming.order.filter fun parent => decide (∀ child ∈ parent.children, opened child)

open Classical in
private theorem mem_openParents (opened : Node → Prop) (parent : StructuralNode) :
    parent ∈ openParents opened ↔ ∀ child ∈ parent.children, opened child := by
  simp [openParents, Programming.mem_order]

/-- The canonical table restricted to inputs whose children are available. -/
noncomputable def openAt (setup : Setup) (served : List HashOutput) : QueryCache HashSpec :=
  Programming.cacheFrom setup.publicSeed setup.table.1 (fullOutput setup.table.1 setup.table.2)
    (openParents (available setup served)) ∅

/-- When all children are available, the open cache gives the full canonical answer. -/
theorem openAt_lookup (setup : Setup) (served : List HashOutput) (parent : StructuralNode)
    (hchildren : ∀ child ∈ parent.children, available setup served child) :
    openAt setup served (canonicalInput setup.publicSeed setup.table.1 parent) =
      some (fullOutput setup.table.1 setup.table.2 parent) := by
  rw [openAt, Programming.cacheFrom_lookup, ite_eq_left ((mem_openParents _ _).mpr hchildren)]

/-- Each answer in the open cache agrees with the warm cache. -/
theorem openAt_le_warm (setup : Setup) (served : List HashOutput) (input : Bytes)
    (answer : HashOutput) (hopen : openAt setup served input = some answer) :
    setup.warm input = some answer := by
  have hsome : openAt setup served input ≠ none := by simp [hopen]
  obtain ⟨parent, rfl⟩ := Programming.cacheFrom_empty_canonical _ _ _ _ _ hsome
  rw [Setup.warm_lookup]
  rw [openAt, Programming.cacheFrom_lookup] at hopen
  split at hopen
  · exact hopen
  · simp at hopen

/-- The reference table at the current ledger, falling back to one fixed base table. -/
noncomputable def reference (setup : Setup) (served : List HashOutput)
    (base : Bytes → HashOutput) (input : Bytes) : HashOutput :=
  (openAt setup served input).getD (base input)

/-- Locate a single-child input and recover the child value carried in its payload. -/
noncomputable def locateGuess (publicSeed : Digest) (input : Bytes) : Option (Node × Digest) := by
  classical
  exact (CanonicalAvailability.locate publicSeed input).bind fun node =>
    if h : ∃ value, CanonicalAvailability.inputOf publicSeed node value = input then
      some (node.child, h.choose)
    else none

/-- The locator recovers both the staked cell and the payload from a candidate input. -/
theorem locateGuess_inputOf (publicSeed : Digest) (node : CanonicalAvailability.SensitiveNode)
    (value : Digest) :
    locateGuess publicSeed (CanonicalAvailability.inputOf publicSeed node value) =
      some (node.child, value) := by
  classical
  unfold locateGuess
  rw [CanonicalAvailability.locate_inputOf]
  simp only [Option.bind_some]
  have h : ∃ guess, CanonicalAvailability.inputOf publicSeed node guess =
      CanonicalAvailability.inputOf publicSeed node value := ⟨value, rfl⟩
  rw [dite_eq_left h, (CanonicalAvailability.inputOf_inj publicSeed h.choose_spec).2]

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
  have hopen : openAt setup served input = none := by
    cases h : openAt setup served input with
    | none => rfl
    | some answer =>
      exact (hne (by simp [reference, full, h, openAt_le_warm _ _ _ _ h])).elim
  have hwarm : setup.warm input ≠ none := by
    intro h
    exact hne (by simp [reference, full, hopen, h])
  obtain ⟨parent, rfl⟩ := setup.canonical_of_warm input hwarm
  have hunavailable : ∃ child ∈ parent.children, ¬ available setup served child := by
    by_contra hall
    push Not at hall
    rw [openAt_lookup _ _ _ hall] at hopen
    contradiction
  obtain ⟨child, hchild, hclosed⟩ := hunavailable
  obtain ⟨node, hparent, hn⟩ := exists_sensitiveNode_of_unavailable_child
    setup.table.1 served parent child hchild hclosed
  refine ⟨child, setup.table.1 child, ?_, fun h => hclosed ((mem_opened _ _ _).1 h), rfl⟩
  rw [← hparent, ← inputOf_eq_canonicalInput, locateGuess_inputOf, hn]

/-- Replace one graph coordinate with all other oracle data held fixed. -/
@[expose] noncomputable def redraw (setup : Setup) (i : Node) (value : Digest) : Setup :=
  ⟨setup.prf, setup.publicSeed, (Function.update setup.table.1 i value, setup.table.2)⟩

/-- For a setup indexed by its graph table, redraw updates one cell. -/
theorem redraw_mk (prf publicSeed : Digest) (cells : Cells) (padding : Padding)
    (i : Node) (value : Digest) :
    redraw ⟨prf, publicSeed, (cells, padding)⟩ i value =
      ⟨prf, publicSeed, (Function.update cells i value, padding)⟩ := rfl

private theorem agreeOff_redraw (setup : Setup) (i : Node) (value : Digest)
    (j : Node) (hne : j ≠ i) : setup.table.1 j = (redraw setup i value).table.1 j := by
  change setup.table.1 j = (Function.update setup.table.1 i value) j
  rw [Function.update_of_ne hne]

/-- Redrawing an unavailable coordinate preserves the public key. -/
theorem pk_redraw (setup : Setup) (served : List HashOutput) (i : Node) (value : Digest)
    (hi : ¬ available setup served i) : (redraw setup i value).pk = setup.pk := by
  have hne : Node.structural topRoot ≠ i := by
    exact fun heq => (not_alwaysAvailable_of_unavailable setup.table.1 served i hi)
      (heq ▸ topRoot_alwaysAvailable)
  exact congrArg (PublicKey.mk setup.publicSeed) (agreeOff_redraw setup i value _ hne).symm

private theorem available_redraw_of_not_alwaysAvailable (setup : Setup) (i : Node)
    (value : Digest) (hi : ¬ AlwaysAvailable i) :
    available (redraw setup i value) = available setup := by
  apply (CanonicalAvailability.available_congr _ _ ?_).symm
  exact fun j hj => agreeOff_redraw setup i value j (fun heq => hi (heq ▸ hj))

/-- Redrawing an unavailable coordinate preserves availability at every ledger. -/
theorem available_redraw (setup : Setup) (served : List HashOutput) (i : Node) (value : Digest)
    (hi : ¬ available setup served i) :
    available (redraw setup i value) = available setup :=
  available_redraw_of_not_alwaysAvailable setup i value
    (not_alwaysAvailable_of_unavailable setup.table.1 served i hi)

/-- Redrawing a coordinate preserves its own release status. -/
theorem opened_redraw_self (setup : Setup) (served : List HashOutput) (i : Node) (value : Digest) :
    i ∈ opened (redraw setup i value) served ↔ i ∈ opened setup served := by
  classical
  simp only [mem_opened]
  by_cases halways : AlwaysAvailable i
  · exact iff_of_true
      (available_of_alwaysAvailable_cells (redraw setup i value).table.1 served halways)
      (available_of_alwaysAvailable_cells setup.table.1 served halways)
  · rw [available_redraw_of_not_alwaysAvailable setup i value halways]

private theorem cacheFrom_congr (publicSeed : Digest) (left right : Cells)
    (leftOutput rightOutput : Programming.Outputs) (parents : List StructuralNode)
    (cache : QueryCache HashSpec)
    (hinput : ∀ parent ∈ parents,
      canonicalInput publicSeed left parent = canonicalInput publicSeed right parent)
    (houtput : ∀ parent ∈ parents, leftOutput parent = rightOutput parent) :
    Programming.cacheFrom publicSeed left leftOutput parents cache =
      Programming.cacheFrom publicSeed right rightOutput parents cache := by
  induction parents generalizing cache with
  | nil => simp only [Programming.cacheFrom_nil]
  | cons parent rest ih =>
    rw [Programming.cacheFrom_cons, Programming.cacheFrom_cons, hinput parent (by simp),
      houtput parent (by simp)]
    exact ih _ (fun p hp => hinput p (by simp [hp])) (fun p hp => houtput p (by simp [hp]))

/-- The open cache is independent of each unavailable coordinate. -/
theorem openAt_redraw (setup : Setup) (served : List HashOutput)
    (i : Node) (value : Digest) (hi : ¬ available setup served i) :
    openAt (redraw setup i value) served = openAt setup served := by
  unfold openAt
  rw [available_redraw setup served i value hi]
  have hne : ∀ j, available setup served j → j ≠ i :=
    fun j hj heq => hi (heq ▸ hj)
  symm
  refine cacheFrom_congr setup.publicSeed _ _ _ _ _ ∅ ?_ ?_
  · intro parent hparent
    exact canonicalInput_congr _ _ _ _ fun child hchild =>
      agreeOff_redraw setup i value child
        (hne child ((mem_openParents _ _).1 hparent child hchild))
  · intro parent hparent
    have havail := available_closed setup.table.1 served parent
      ((mem_openParents _ _).1 hparent)
    exact congrArg (fun cell => cell ++ setup.table.2 parent)
      (agreeOff_redraw setup i value _ (hne _ havail))

/-- The open reference oracle is independent of each unavailable coordinate. -/
theorem reference_redraw (setup : Setup) (served : List HashOutput)
    (base : Bytes → HashOutput) (i : Node) (value : Digest)
    (hi : ¬ available setup served i) :
    reference (redraw setup i value) served base = reference setup served base := by
  funext input
  rw [reference, reference, openAt_redraw setup served i value hi]

/-- Both overlays answer the signing digest from the common base table. -/
theorem signingDigest (setup : Setup) (hgood : setup.Good) (served : List HashOutput)
    (base : Bytes → HashOutput) (randomizer : Digest) (framed : Bytes) :
    let input := Hashing.messageInput randomizer setup.pk framed
    reference setup served base input = base input ∧ full setup base input = base input := by
  dsimp only
  have h := setup.warm_messageInput hgood.2 randomizer framed
  have hopen : openAt setup served (Hashing.messageInput randomizer setup.pk framed) = none := by
    cases ho : openAt setup served (Hashing.messageInput randomizer setup.pk framed) with
    | none => rfl
    | some value =>
      have h' := openAt_le_warm _ _ _ _ ho
      rw [h] at h'
      contradiction
  simp only [reference, full, hopen, h, Option.getD_none, and_self]

/-- If a signed digest still leaves the coordinate unavailable, the assembled signature is
independent of its value. -/
theorem cellSig_redraw (setup : Setup) (served : List HashOutput)
    (i : Node) (value randomizer : Digest) (digest : HashOutput) (hserved : digest ∈ served)
    (hi : ¬ available setup served i) :
    cellSig (redraw setup i value).warm (redraw setup i value).sk randomizer digest =
      cellSig setup.warm setup.sk randomizer digest := by
  symm
  refine cellSig_congr setup.publicSeed setup.prf setup.prf setup.table
    (redraw setup i value).table (disclosed served) (fun node hnode => ?_)
    randomizer digest (fun tree => ?_)
  · exact agreeOff_redraw setup i value node (fun heq => hi (heq ▸ hnode))
  · exact forsIndex_mem_disclosed hserved tree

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
  cases request.frame with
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
  draw.map fun pair => (cellSig setup.warm setup.sk pair.1 pair.2).toBytes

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

/-- Invalid framing keeps a branch with an absent reply and the original ledger. -/
theorem signingStepBeforeRelease_of_frame_none (setup : Setup) (served : List HashOutput)
    (base : Bytes → HashOutput) (memo : Bytes → Digest) (request : Message) (i : Node)
    (hframe : request.frame = none) (hi : ¬ available setup served i) :
    signingStepBeforeRelease setup served base memo request i = some (none, served) := by
  classical
  simp only [signingStepBeforeRelease, drawSigningDigest, hframe, Option.map_none,
    serveSigningDigest, Option.elim_none, hi, ite_false, assembleSignature]

open Classical in
/-- The parked step stops exactly when the next ledger releases the coordinate. -/
theorem signingStepBeforeRelease_eq_none_iff (setup : Setup) (served : List HashOutput)
    (base : Bytes → HashOutput) (memo : Bytes → Digest) (request : Message) (i : Node) :
    signingStepBeforeRelease setup served base memo request i = none ↔
      available setup
        (signingStep setup served (reference setup served base) memo request).2 i := by
  rw [signingStepBeforeRelease_eq]
  by_cases h : available setup
    (signingStep setup served (reference setup served base) memo request).2 i <;> simp [h]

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
