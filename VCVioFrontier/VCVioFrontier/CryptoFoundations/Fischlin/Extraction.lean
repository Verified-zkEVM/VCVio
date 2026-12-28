/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
-- frontier: CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sigma

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sigma
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import PolyFunFrontier.Realizability.Adequacy.Derivation
public import VCVio.CryptoFoundations.Fischlin.KnowledgeSoundness.Induction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import PolyFunFrontier.Realizability.Adequacy.Sigma

/-!
# Fischlin's online extractor as one polynomial-time machine

`Fischlin.onlineExtract` searches a random-oracle log for a second accepting transcript of one
repetition of a Fischlin proof and runs the Σ-extractor on the two transcripts it finds.
`Fischlin.onlineExtract_isPPTOn` states that one probabilistic polynomial-time machine computes
it when the Σ-verifier runs in polynomial time and the Σ-extractor is strict PPT. The number of
repetitions `ρ` and the hash length `b` are part of the input, so one machine serves every choice
of them.

The input (`encExtractorInput`) is a dependent pair. Both parameters come first, in unary. Then
come the statement, the proof's entries as a framed list and the log's records as a framed list.
Each record is a flat query with the repetition in unary and the hash value in binary. At every
choice of the parameters, this is the encoding of one flat type, `FlatExtractorInput`, through
`flatView`. The machine therefore reads the parameters and the flat input apart.

On the flat input, `flatFindWitness` is the search of `fischlinFindWitness`
(`flatFindWitness_flatView`). It goes over the proof's entries numbered by repetition and, for the
first repetition that has a record `flatInspect` accepts, returns the two transcripts that
`flatInspect` gives for the first such record of the log.

The certificate is a derivation from the realizability rules on every input, with no machine
built by hand. Two nested `IsPolyRealizableWithSilentOn.findSomeM?_multiTapePolyTime` cover the
search, whose steps are pure. `IsPolyRealizableWithSilentOn.bindWith` and
`IsPolyRealizableWithSilentOn.branch` act on its result, with
`isPolyRealizableWithSilentOn_handledCall` for the one call of the Σ-extractor. The machine reads
the flat input off the encoded input through `ComputableInPolyTime.sigmaView`.
-/

public section

namespace Fischlin

open OracleSpec Turing.MultiTapeTM

variable {Stmt Wit Commit PrvState Chal Resp M : Type} {rel : Stmt → Wit → Bool}

/-! ## The input as flat lists -/

/-- A query of the random oracle as a flat record: the statement, the message, the commitment
list, the repetition as a number, the challenge and the response. -/
abbrev FlatROInput (Stmt Commit Chal Resp M : Type) :=
  Stmt × M × List Commit × ℕ × Chal × Resp

/-- The input of the online extractor as flat lists: the statement, the proof's entries in order,
and the log's records, each a flat query with its hash value as a number. -/
abbrev FlatExtractorInput (Stmt Commit Chal Resp M : Type) :=
  Stmt × List (Commit × Chal × Resp) × List (FlatROInput Stmt Commit Chal Resp M × ℕ)

/-- The input of the online extractor: the number of repetitions `ρ` and the hash length `b`, then
the statement, a proof with `ρ` repetitions and a log of the random oracle with `b`-bit hashes. -/
abbrev ExtractorInput (Stmt Commit Chal Resp M : Type) :=
  Σ pb : ℕ × ℕ, Stmt × FischlinProof Commit Chal Resp pb.1 ×
    QueryLog (fischlinROSpec Stmt Commit Chal Resp pb.1 pb.2 M)

/-- A query of the random oracle as a flat record. -/
@[expose] def flatQuery {ρ : ℕ} (query : FischlinROInput Stmt Commit Chal Resp ρ M) :
    FlatROInput Stmt Commit Chal Resp M :=
  (query.stmt, query.msg, query.comList, query.rep, query.chal, query.resp)

theorem flatQuery_injective {ρ : ℕ} :
    Function.Injective (flatQuery (Stmt := Stmt) (Commit := Commit) (Chal := Chal)
      (Resp := Resp) (M := M) (ρ := ρ)) := by
  rintro ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ h
  simp only [flatQuery, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, hrep, rfl, rfl⟩ := h
  obtain rfl := Fin.ext hrep
  rfl

/-- The input of the online extractor at fixed parameters as flat lists. -/
@[expose] def flatView (pb : ℕ × ℕ)
    (input : Stmt × FischlinProof Commit Chal Resp pb.1 ×
      QueryLog (fischlinROSpec Stmt Commit Chal Resp pb.1 pb.2 M)) :
    FlatExtractorInput Stmt Commit Chal Resp M :=
  (input.1, List.ofFn input.2.1, input.2.2.map fun entry => (flatQuery entry.1, (entry.2 : ℕ)))

theorem flatView_injective (pb : ℕ × ℕ) :
    Function.Injective (flatView (Stmt := Stmt) (Commit := Commit) (Chal := Chal) (Resp := Resp)
      (M := M) pb) := by
  rintro ⟨x, proof, log⟩ ⟨x', proof', log'⟩ h
  simp only [flatView, Prod.mk.injEq] at h
  obtain ⟨rfl, hproof, hlog⟩ := h
  obtain rfl := List.ofFn_injective hproof
  obtain rfl := List.map_injective_iff.mpr (fun entry entry' hentry => by
    obtain ⟨_, _⟩ := entry
    obtain ⟨_, _⟩ := entry'
    simp only [Prod.mk.injEq] at hentry
    obtain rfl := flatQuery_injective hentry.1
    obtain rfl := Fin.ext hentry.2
    rfl) hlog
  rfl

/-- A flat query: its fields in order, the repetition in unary. -/
@[expose] def encFlatROInput (eS : Stmt ↪ List Bool) (eC : Commit ↪ List Bool)
    (eCh : Chal ↪ List Bool) (eR : Resp ↪ List Bool) (eM : M ↪ List Bool) :
    FlatROInput Stmt Commit Chal Resp M ↪ List Bool :=
  encProd eS (encProd eM (encProd (encList eC) (encProd encUnary (encProd eCh eR))))

/-- The flat input: the statement, the framed list of the proof's entries, and the framed list of
the log's records, each hash value in binary. -/
@[expose] def encFlatExtractorInput (eS : Stmt ↪ List Bool) (eC : Commit ↪ List Bool)
    (eCh : Chal ↪ List Bool) (eR : Resp ↪ List Bool) (eM : M ↪ List Bool) :
    FlatExtractorInput Stmt Commit Chal Resp M ↪ List Bool :=
  encProd eS (encProd (encList (encProd eC (encProd eCh eR)))
    (encList (encProd (encFlatROInput eS eC eCh eR eM) encNat)))

/-- The input of the online extractor: both parameters in unary, then the flat view of the rest. -/
@[expose] def encExtractorInput (eS : Stmt ↪ List Bool) (eC : Commit ↪ List Bool)
    (eCh : Chal ↪ List Bool) (eR : Resp ↪ List Bool) (eM : M ↪ List Bool) :
    ExtractorInput Stmt Commit Chal Resp M ↪ List Bool :=
  encSigma (encProd encUnary encUnary) fun pb =>
    (⟨flatView pb, flatView_injective pb⟩ : _ ↪ _).trans
      (encFlatExtractorInput eS eC eCh eR eM)

/-! ## The search on the flat input -/

section Search

variable [DecidableEq Stmt] [DecidableEq Commit] [DecidableEq Chal]

/-- Inspect one record `((stmt, msg, comList, rep, chal, resp), hash)` of the log for the proof
entry `((com, chal', resp'), i)` of repetition `i`: the record must carry the statement `x`, the
proof's commitments `coms` and the repetition `i`, verify against `com`, and have a challenge other
than `chal'`. It then gives both transcripts. -/
@[expose] def flatInspect (σ : SigmaProtocol ProbComp Stmt Wit Commit PrvState Chal Resp rel)
    (x : Stmt) (coms : List Commit) (entry : (Commit × Chal × Resp) × ℕ)
    (record : FlatROInput Stmt Commit Chal Resp M × ℕ) : Option (Chal × Resp × Chal × Resp) :=
  if record.1.1 == x && record.1.2.2.1 == coms && record.1.2.2.2.1 == entry.2
      && σ.verify x entry.1.1 record.1.2.2.2.2.1 record.1.2.2.2.2.2
      && decide (record.1.2.2.2.2.1 ≠ entry.1.2.1) then
    some (entry.1.2.1, entry.1.2.2, record.1.2.2.2.2.1, record.1.2.2.2.2.2)
  else none

/-- The search of the online extractor on the flat input: for the first repetition of the proof
that has a record of the log that `flatInspect` accepts, the two transcripts that `flatInspect`
gives for the first such record. -/
@[expose] def flatFindWitness (σ : SigmaProtocol ProbComp Stmt Wit Commit PrvState Chal Resp rel)
    (z : FlatExtractorInput Stmt Commit Chal Resp M) : Option (Chal × Resp × Chal × Resp) :=
  z.2.1.zipIdx.findSome? fun entry =>
    z.2.2.findSome? (flatInspect σ z.1 (z.2.1.map Prod.fst) entry)

-- Generic: belongs in core beside `List.getElem_zipIdx`, as `List.zipIdx_ofFn`.
private theorem zipIdx_ofFn {α : Type} {n : ℕ} (f : Fin n → α) :
    (List.ofFn f).zipIdx = (List.finRange n).map fun i => (f i, (i : ℕ)) := by
  apply List.ext_getElem (by simp)
  intro k h₁ h₂
  simp

/-- The search on the flat view is the search of `onlineExtract`. -/
theorem flatFindWitness_flatView
    (σ : SigmaProtocol ProbComp Stmt Wit Commit PrvState Chal Resp rel) (ρ b : ℕ) (x : Stmt)
    (π : FischlinProof Commit Chal Resp ρ)
    (log : QueryLog (fischlinROSpec Stmt Commit Chal Resp ρ b M)) :
    flatFindWitness σ (flatView (ρ, b) (x, π, log)) =
      fischlinFindWitness σ ρ b M x π log := by
  simp only [flatFindWitness, flatView, fischlinFindWitness, zipIdx_ofFn, List.findSome?_map,
    List.map_ofFn]
  rfl

end Search

/-! ## The certificate -/

section Certificate

open PFunctor PFunctor.DynSystem.DynComputation Cslib Cslib.Probability

/-- Two transcripts: both challenges and both responses. -/
private abbrev encTranscripts (eCh : Chal ↪ List Bool) (eR : Resp ↪ List Bool) :
    Chal × Resp × Chal × Resp ↪ List Bool :=
  encProd eCh (encProd eR (encProd eCh eR))

/-- A proof entry numbered by its repetition, in unary. -/
private abbrev encEntry (eC : Commit ↪ List Bool) (eCh : Chal ↪ List Bool)
    (eR : Resp ↪ List Bool) : (Commit × Chal × Resp) × ℕ ↪ List Bool :=
  encProd (encProd eC (encProd eCh eR)) encUnary

/-- A record of the log, its hash value in binary. -/
private abbrev encRecord (eS : Stmt ↪ List Bool) (eC : Commit ↪ List Bool)
    (eCh : Chal ↪ List Bool) (eR : Resp ↪ List Bool) (eM : M ↪ List Bool) :
    FlatROInput Stmt Commit Chal Resp M × ℕ ↪ List Bool :=
  encProd (encFlatROInput eS eC eCh eR eM) encNat

/-- The interface of the online extractor: one kind of request, the Σ-extractor's call on two
transcripts, answered by a witness. -/
private abbrev ExtractCall (Chal Resp Wit : Type) : PFunctor.{0, 0} :=
  PFunctor.sigma fun _ : Unit => monomial (Chal × Resp × Chal × Resp) Wit

/-- The flat input, the encoding `out` of results, and the requests and answered requests of the
Σ-extractor's call. -/
private noncomputable abbrev searchBoundary {β : Type} (eS : Stmt ↪ List Bool)
    (eC : Commit ↪ List Bool) (eCh : Chal ↪ List Bool) (eR : Resp ↪ List Bool)
    (eM : M ↪ List Bool) (eW : Wit ↪ List Bool) (out : β ↪ List Bool) :
    Boundary StepClass.multiTapePolyTime (ExtractCall Chal Resp Wit)
      (FlatExtractorInput Stmt Commit Chal Resp M) β :=
  ⟨encFlatExtractorInput eS eC eCh eR eM, out,
    encSigma (encFinite Unit) fun _ => encTranscripts eCh eR,
    encSigmaIdx (encSigma (encFinite Unit) fun _ => encTranscripts eCh eR) fun _ => eW⟩

variable [DecidableEq Stmt] [DecidableEq Commit] [DecidableEq Chal]
  {eS : Stmt ↪ List Bool} {eC : Commit ↪ List Bool} {eCh : Chal ↪ List Bool}
  {eR : Resp ↪ List Bool} {eM : M ↪ List Bool}

/-- Inspecting one record runs in polynomial time when the Σ-verifier does. -/
private theorem computableInPolyTime_inspect
    (σ : SigmaProtocol _root_.ProbComp Stmt Wit Commit PrvState Chal Resp rel)
    (hverify : ComputableInPolyTime (fun q : Stmt × Commit × Chal × Resp =>
      σ.verify q.1 q.2.1 q.2.2.1 q.2.2.2) (encProd eS (encProd eC (encProd eCh eR))) encBool) :
    ComputableInPolyTime
      (fun p : (FlatExtractorInput Stmt Commit Chal Resp M × ((Commit × Chal × Resp) × ℕ)) ×
          (FlatROInput Stmt Commit Chal Resp M × ℕ) =>
        flatInspect σ p.1.1.1 (p.1.1.2.1.map Prod.fst) p.1.2 p.2)
      (encProd (encProd (encFlatExtractorInput eS eC eCh eR eM) (encEntry eC eCh eR))
        (encRecord eS eC eCh eR eM))
      (encOption (encTranscripts eCh eR)) := by
  unfold encFlatExtractorInput encFlatROInput
  have hcoms : ComputableInPolyTime
      (fun p : (FlatExtractorInput Stmt Commit Chal Resp M × ((Commit × Chal × Resp) × ℕ)) ×
          (FlatROInput Stmt Commit Chal Resp M × ℕ) => p.1.1.2.1.map Prod.fst)
      (encProd (encProd (encProd eS (encProd (encList (encProd eC (encProd eCh eR)))
        (encList (encProd (encProd eS (encProd eM (encProd (encList eC)
          (encProd encUnary (encProd eCh eR))))) encNat)))) (encEntry eC eCh eR))
        (encProd (encProd eS (encProd eM (encProd (encList eC)
          (encProd encUnary (encProd eCh eR))))) encNat))
      (encList eC) :=
    ComputableInPolyTime.mapWith (f := fun q : Unit × (Commit × Chal × Resp) => q.2.1)
      (par := fun _ => ()) (encP := encUnit) (encA := encProd eC (encProd eCh eR)) (encB := eC)
      (by fun_prop) (.const ()) (by fun_prop)
  unfold flatInspect
  refine ComputableInPolyTime.ite (encC := encBool) ?_ (by fun_prop) (.const none)
  refine ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' ?_ ?_) ?_) ?_) ?_
  · exact ComputableInPolyTime.beq (by fun_prop) (by fun_prop)
  · exact ComputableInPolyTime.beq (by fun_prop) hcoms
  · exact ComputableInPolyTime.beq (by fun_prop) (by fun_prop)
  · exact hverify.comp (g := fun p : (FlatExtractorInput Stmt Commit Chal Resp M ×
      ((Commit × Chal × Resp) × ℕ)) × (FlatROInput Stmt Commit Chal Resp M × ℕ) =>
        (p.1.1.1, p.1.2.1.1, p.2.1.2.2.2.2.1, p.2.1.2.2.2.2.2)) (by fun_prop)
  · exact (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.decide_eq'
      (left := fun p => p.2.1.2.2.2.2.1) (right := fun p => p.1.2.1.2.1) (encB := eCh)
      (by fun_prop) (by fun_prop))).of_enc_eq fun p => by rw [decide_not]; rfl

/-- **The online extractor is one PPT machine.** When the Σ-verifier runs in polynomial time and
the Σ-extractor is strict PPT, one probabilistic polynomial-time machine maps the encoded number
of repetitions, hash length, statement, proof and log to the encoded result of `onlineExtract`.
The parameters are part of the input, so the same machine serves every choice of them. -/
theorem onlineExtract_isPPTOn
    (σ : SigmaProtocol _root_.ProbComp Stmt Wit Commit PrvState Chal Resp rel)
    {eW : Wit ↪ List Bool}
    (hverify : ComputableInPolyTime (fun q : Stmt × Commit × Chal × Resp =>
      σ.verify q.1 q.2.1 q.2.2.1 q.2.2.2) (encProd eS (encProd eC (encProd eCh eR))) encBool)
    (hextract : IsPPTOn (encProd eCh (encProd eR (encProd eCh eR))) eW fun q =>
      σ.extract q.1 q.2.1 q.2.2.1 q.2.2.2) :
    IsPPTOn (encExtractorInput eS eC eCh eR eM) (encOption eW)
      fun z => onlineExtract σ z.1.1 z.1.2 M z.2.1 z.2.2.1 z.2.2.2 := by
  -- The realizability predicates (`Realization`, `IsPolyRealizableWithSilentOn`) take decidable
  -- equality of requests; the statement does not need it.
  let _ : DecidableEq Resp := Classical.decEq Resp
  -- The Σ-extractor answers the one kind of request.
  let procedure : Unit → Handler Cslib.ProbComp (monomial (Chal × Resp × Chal × Resp) Wit) :=
    fun _ => ⟨fun q => σ.extract q.1 q.2.1 q.2.2.1 q.2.2.2⟩
  have access := SigmaAccess.of_isPPTOn (Kind := Unit)
    (Payload := fun _ => Chal × Resp × Chal × Resp) (Answer := fun _ => Wit) (encFinite Unit)
    (encPayload := fun _ => encTranscripts eCh eR) (encAnswer := fun _ => eW)
    (procedure := procedure) fun _ => hextract
  let allows : ∀ position, (ExtractCall Chal Resp Wit).B position → Prop :=
    fun position answer =>
      answer ∈ (Cslib.ProbComp.eval ((Handler.sigma procedure) position)).support
  -- The records of the log against one proof entry.
  have hinner := IsPolyRealizableWithSilentOn.findSomeM?_multiTapePolyTime
    (bd := (searchBoundary eS eC eCh eR eM eW (encTranscripts eCh eR)).withInput
      (encProd (encFlatExtractorInput eS eC eCh eR eM) (encEntry eC eCh eR)))
    access.position (elemEnc := encRecord eS eC eCh eR eM) (allows := allows) (s := Set.univ)
    (step := fun p record => pure (flatInspect σ p.1.1 (p.1.2.1.map Prod.fst) p.2 record))
    (isPolyRealizableWithSilentOn_ofFn (s := Set.univ) (computableInPolyTime_inspect σ hverify))
    (list := fun p => p.1.2.2) (by unfold encFlatExtractorInput; fun_prop)
    fun _ _ _ _ => Set.mem_univ _
  -- The proof's entries numbered by repetition.
  have hentries : ComputableInPolyTime
      (fun z : FlatExtractorInput Stmt Commit Chal Resp M => z.2.1.zipIdx)
      (encFlatExtractorInput eS eC eCh eR eM) (encList (encEntry eC eCh eR)) := by
    unfold encFlatExtractorInput
    fun_prop
  have hsearch := IsPolyRealizableWithSilentOn.findSomeM?_multiTapePolyTime
    (bd := searchBoundary eS eC eCh eR eM eW (encTranscripts eCh eR)) access.position
    (elemEnc := encEntry eC eCh eR) (allows := allows) (s := Set.univ)
    (step := fun z entry =>
      z.2.2.findSomeM? fun record => pure (flatInspect σ z.1 (z.2.1.map Prod.fst) entry record))
    hinner hentries fun _ _ _ _ => Set.mem_univ _
  -- The call of the Σ-extractor on the transcripts found, or no witness.
  have hcall := isPolyRealizableWithSilentOn_handledCall
    (bd := (searchBoundary eS eC eCh eR eM eW (encOption eW)).withInput (encTranscripts eCh eR))
    access () (payload := id) (g := fun p : (Chal × Resp × Chal × Resp) × Wit => some p.2)
    (s := Set.univ) ComputableInPolyTime.id' ((ComputableInPolyTime.optionSome _).comp
      (ComputableInPolyTime.snd _ _))
  have hnone := isPolyRealizableWithSilentOn_ofFn (allows := allows) (s := Set.univ)
    (bd := (((searchBoundary eS eC eCh eR eM eW (encOption eW)).withInput
      (encTranscripts eCh eR)).withSilent).withInput encUnit)
    (f := fun _ : Unit => (none : Option Wit)) (.const none)
  have htest : ComputableInPolyTime
      (fun pair : Option (Chal × Resp × Chal × Resp) ×
          FlatExtractorInput Stmt Commit Chal Resp M =>
        pair.1.elim (Sum.inr ()) Sum.inl)
      (encProd (encOption (encTranscripts eCh eR)) (encFlatExtractorInput eS eC eCh eR eM))
      (encSum (encTranscripts eCh eR) encUnit) :=
    ComputableInPolyTime.optionElimWithInput (by fun_prop) (.const _)
      ((ComputableInPolyTime.sumInl _ _).comp (ComputableInPolyTime.snd _ _))
  -- Either side of the test runs on every input.
  have hbranch : IsPolyRealizableWithSilentOn StepClass.multiTapePolyTime
      (((searchBoundary eS eC eCh eR eM eW (encTranscripts eCh eR)).withOut
        (encOption (encTranscripts eCh eR))).withSilent.strongMid (encOption eW))
      allows Set.univ fun pair => Sum.elim
        (fun q => FreeM.lift (P := ExtractCall Chal Resp Wit) (sigma.mk () q) >>= fun w =>
          pure (some w))
        (fun _ => pure none) (pair.1.elim (Sum.inr ()) Sum.inl) :=
    (hcall.branch hnone htest).mono fun _ _ => by simp
  have hprog := hsearch.bindWith (outRep := encOption eW)
    (next := fun _ (found : Option (Chal × Resp × Chal × Resp)) => Sum.elim
      (fun q => FreeM.lift (P := ExtractCall Chal Resp Wit) (sigma.mk () q) >>= fun w =>
        pure (some w))
      (fun _ => pure none) (found.elim (Sum.inr ()) Sum.inl))
    (hbranch.mono fun _ _ => Set.mem_univ _)
  have hview : ComputableInPolyTime (fun z : ExtractorInput Stmt Commit Chal Resp M =>
      flatView z.1 z.2) (encExtractorInput eS eC eCh eR eM)
      (encFlatExtractorInput eS eC eCh eR eM) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.sigmaView (encProd encUnary encUnary)
      (encFlatExtractorInput eS eC eCh eR eM) flatView fun _ _ => rfl)
  refine ((IsPolyRealizableWithSilentOn.isPPTOn
    (bd := searchBoundary eS eC eCh eR eM eW (encOption eW)) (Handler.sigma procedure)
    access.isPPTOn hprog).preprocess hview).congr fun z => congrArg Cslib.ProbComp.eval ?_
  obtain ⟨⟨ρ, b⟩, x, π, log⟩ := z
  simp only [List.findSomeM?_pure, pure_bind]
  change PFunctor.FreeM.liftM (Handler.sigma procedure) (Sum.elim _ _
    ((flatFindWitness σ (flatView (ρ, b) (x, π, log))).elim (Sum.inr ()) Sum.inl)) = _
  rw [flatFindWitness_flatView, onlineExtract_eq_match]
  rcases fischlinFindWitness σ ρ b M x π log with _ | ⟨chal₁, resp₁, chal₂, resp₂⟩
  · rfl
  · simp only [Option.elim_some, Sum.elim_inl, PFunctor.FreeM.liftM_bind,
      PFunctor.FreeM.liftM_lift, PFunctor.FreeM.liftM_pure]
    rw [map_eq_bind_pure_comp]
    rfl

/-- The strict machine sees the prover log used by the knowledge experiment.
The same machine serves every repetition count and hash length. -/
theorem onlineExtract_isPPTOn_and_knowledgeSoundness
    [DecidableEq Resp] [FinEnum Chal] [Inhabited Chal] [Inhabited Resp] [DecidableEq M]
    (σ : SigmaProtocol _root_.ProbComp Stmt Wit Commit PrvState Chal Resp rel)
    (hr : GenerableRelation Stmt Wit rel) {eW : Wit ↪ List Bool}
    (hverify : ComputableInPolyTime (fun q : Stmt × Commit × Chal × Resp =>
      σ.verify q.1 q.2.1 q.2.2.1 q.2.2.2) (encProd eS (encProd eC (encProd eCh eR))) encBool)
    (hextract : IsPPTOn (encProd eCh (encProd eR (encProd eCh eR))) eW fun q =>
      σ.extract q.1 q.2.1 q.2.2.1 q.2.2.2)
    (ρ b S : ℕ) (hss : σ.SpeciallySound) (hur : σ.UniqueResponses)
    (adv : KnowledgeSoundnessAdversary (Stmt := Stmt) (Commit := Commit)
      (Chal := Chal) (Resp := Resp) ρ b M)
    (Q : ℕ) (hρ : 0 < ρ)
    (hQ : ∀ x msg, ROQueryBound ρ b M (adv.run x msg) Q)
    (x : Stmt) (msg : M) :
    let extract := fun r bits => onlineExtract σ r bits M
    (IsPPTOn (encExtractorInput eS eC eCh eR eM) (encOption eW)
      fun z => extract z.1.1 z.1.2 z.2.1 z.2.2.1 z.2.2.2) ∧
    knowledgeSoundnessExperiment σ hr ρ b S M adv.run x msg =
      knowledgeSoundnessExperimentWith σ hr ρ b S M (extract ρ b) adv.run x msg ∧
    𝒟[knowledgeSoundnessExperiment σ hr ρ b S M adv.run x msg] {true}
      ≤ knowledgeSoundnessError Q ρ b S :=
  ⟨onlineExtract_isPPTOn σ hverify hextract, rfl,
    knowledgeSoundness σ hr ρ b S M hss hur adv Q hρ hQ x msg⟩

end Certificate

end Fischlin
