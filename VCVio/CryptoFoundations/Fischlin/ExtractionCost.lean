/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.CryptoFoundations.Fischlin.KnowledgeSoundness.Extraction
import all VCVio.CryptoFoundations.Fischlin.KnowledgeSoundness.Extraction

/-!
# Running time of Fischlin's online extractor

The extractor's work is accounted at two boundaries.

`onlineExtractWithScanCount` counts the log records the extractor inspects: an instrumented
`findSome?` whose counter erases to `onlineExtract` (`onlineExtractWithScanCount_fst`), with at
most `ρ · |log|` inspections (`onlineExtractWithScanCount_le`). A record inspection there is a
unit of work, not a constant-time step: it may compare a whole commitment vector and run the
Σ-verifier.

`onlineExtractProg` prices those steps. It is the extractor written as a free program whose
requests are its primitive operations (`OnlineExtractOp`): comparisons of statements,
commitments, repetition indices and challenges, runs of the Σ-verifier, and the one run of the
Σ-extractor. Walking the repetitions and the log is free at this boundary. Answering the requests
with `onlineExtractImpl`, by the actual comparisons and the Σ-protocol, gives back
`onlineExtract` (`simulateQ_onlineExtractImpl_onlineExtractProg`). Under a price list
`OnlineExtractPrices`, the program runs within
`ρ · |log| · (t_stmt + ρ · t_commit + t_rep + t_verify + t_chal) + t_extract` whatever the
requests answer (`onlineExtractProg_isChargeBound`). `onlineExtract_runningTime_and_success`
pairs this bound with knowledge soundness on the same runs of the prover.
-/

public section

open OracleComp OracleSpec

namespace Fischlin

/-! ## Counting record inspections -/

section ScanCount

private def scanWithCost {A B : Type} (f : A → Option B × ℕ) : List A → Option B × ℕ
  | [] => (none, 0)
  | x :: xs =>
    let (result, cost) := f x
    match result with
    | some y => (some y, cost)
    | none =>
      let (tail, tailCost) := scanWithCost f xs
      (tail, cost + tailCost)

private theorem scanWithCost_fst {A B : Type} (f : A → Option B × ℕ) (xs : List A) :
    (scanWithCost f xs).1 = xs.findSome? (fun x => (f x).1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [scanWithCost, List.findSome?_cons]
    cases (f x).1 <;> simp [ih]

private theorem scanWithCost_le {A B : Type} (f : A → Option B × ℕ)
    (xs : List A) (k : ℕ) (hk : ∀ x ∈ xs, (f x).2 ≤ k) :
    (scanWithCost f xs).2 ≤ xs.length * k := by
  induction xs with
  | nil => simp [scanWithCost]
  | cons x xs ih =>
    have hx := hk x (by simp)
    have ht := ih (fun y hy => hk y (by simp [hy]))
    simp only [scanWithCost]
    cases (f x).1 <;> simp only [List.length_cons, Nat.add_mul, Nat.one_mul] <;> omega

private theorem scanWithCost_none {A B : Type} (xs : List A) :
    scanWithCost (fun _ => ((none : Option B), 0)) xs = (none, 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [scanWithCost, ih, zero_add]

variable {Stmt Wit Commit PrvState Chal Resp : Type} {rel : Stmt → Wit → Bool}
variable [DecidableEq Stmt] [DecidableEq Commit] [DecidableEq Chal]
variable (σ : SigmaProtocol ProbComp Stmt Wit Commit PrvState Chal Resp rel) (ρ b : ℕ) (M : Type)

private def scanRecords (x : Stmt) (π : FischlinProof Commit Chal Resp ρ)
    (log : QueryLog (fischlinROSpec Stmt Commit Chal Resp ρ b M)) :
    Option (Chal × Resp × Chal × Resp) × ℕ :=
  scanWithCost (fun i : Fin ρ =>
    scanWithCost (fun entry =>
      (if entry.1.stmt == x && entry.1.comList == List.ofFn (fun j => (π j).1) &&
          entry.1.rep == i && σ.verify x (π i).1 entry.1.chal entry.1.resp &&
          decide (entry.1.chal ≠ (π i).2.1) then
        some ((π i).2.1, (π i).2.2, entry.1.chal, entry.1.resp)
      else none, 1)) log) (List.finRange ρ)

private theorem scanRecords_fst (x : Stmt) (π : FischlinProof Commit Chal Resp ρ)
    (log : QueryLog (fischlinROSpec Stmt Commit Chal Resp ρ b M)) :
    (scanRecords σ ρ b M x π log).1 = fischlinFindWitness σ ρ b M x π log := by
  simp [scanRecords, scanWithCost_fst, fischlinFindWitness]

/-- Counted record inspections, with the same optional witness as the actual online extractor. -/
def onlineExtractWithScanCount (x : Stmt) (π : FischlinProof Commit Chal Resp ρ)
    (log : QueryLog (fischlinROSpec Stmt Commit Chal Resp ρ b M)) :
    ProbComp (Option Wit × ℕ) := do
  let (result, cost) := scanRecords σ ρ b M x π log
  let witness ← match result with
    | some (c₁, r₁, c₂, r₂) => some <$> σ.extract c₁ r₁ c₂ r₂
    | none => pure none
  return (witness, cost)

/-- An empty query log contains no records to inspect. -/
theorem onlineExtractWithScanCount_nil (x : Stmt) (π : FischlinProof Commit Chal Resp ρ) :
    onlineExtractWithScanCount σ ρ b M x π [] = pure (none, 0) := by
  simp only [onlineExtractWithScanCount, scanRecords, scanWithCost, scanWithCost_none, pure_bind]

/-- With no repetitions the extractor never inspects the log. -/
theorem onlineExtractWithScanCount_zero (x : Stmt) (π : FischlinProof Commit Chal Resp 0)
    (log : QueryLog (fischlinROSpec Stmt Commit Chal Resp 0 b M)) :
    onlineExtractWithScanCount σ 0 b M x π log = pure (none, 0) := by
  simp only [onlineExtractWithScanCount, scanRecords, List.finRange_zero, scanWithCost, pure_bind]

/-- A matching first record at the sole repetition stops the scan after one inspection. -/
theorem onlineExtractWithScanCount_cons_of_match (x : Stmt)
    (π : FischlinProof Commit Chal Resp 1)
    (e : (_t : FischlinROInput Stmt Commit Chal Resp 1 M) × Fin (2 ^ b))
    (log : QueryLog (fischlinROSpec Stmt Commit Chal Resp 1 b M))
    (hx : e.1.stmt = x) (hcom : e.1.comList = List.ofFn (fun j => (π j).1))
    (hv : σ.verify x (π 0).1 e.1.chal e.1.resp = true)
    (hne : e.1.chal ≠ (π 0).2.1) :
    onlineExtractWithScanCount σ 1 b M x π (e :: log) =
      (fun w => (some w, 1)) <$> σ.extract (π 0).2.1 (π 0).2.2 e.1.chal e.1.resp := by
  have hrep : e.1.rep = 0 := Subsingleton.elim _ _
  simp [onlineExtractWithScanCount, scanRecords, show List.finRange 1 = [0] from rfl, scanWithCost,
    hx, hcom, hv, hne, hrep, monad_norm]

/-- Erasing the inspection count recovers the actual extractor, including its failure branch. -/
theorem onlineExtractWithScanCount_fst (x : Stmt) (π : FischlinProof Commit Chal Resp ρ)
    (log : QueryLog (fischlinROSpec Stmt Commit Chal Resp ρ b M)) :
    Prod.fst <$> onlineExtractWithScanCount σ ρ b M x π log =
      onlineExtract σ ρ b M x π log := by
  simp only [onlineExtractWithScanCount]
  rw [scanRecords_fst, onlineExtract_eq_match]
  cases fischlinFindWitness σ ρ b M x π log with
  | none => simp
  | some result => rcases result with ⟨c₁, r₁, c₂, r₂⟩; simp [monad_norm]

/-- The nested search inspects at most `ρ * log.length` records. This counts repeated visits
across repetitions; comparing commitment vectors or evaluating the verifier has separate cost. -/
theorem onlineExtractWithScanCount_le (x : Stmt) (π : FischlinProof Commit Chal Resp ρ)
    (log : QueryLog (fischlinROSpec Stmt Commit Chal Resp ρ b M))
    {z : Option Wit × ℕ} (hz : z ∈ support (onlineExtractWithScanCount σ ρ b M x π log)) :
    z.2 ≤ ρ * log.length := by
  have hs : (scanRecords σ ρ b M x π log).2 ≤ ρ * log.length := by
    unfold scanRecords
    simpa using scanWithCost_le _ (List.finRange ρ) log.length (by
      intro i _
      simpa using scanWithCost_le _ log 1 (by simp))
  cases hscan : scanRecords σ ρ b M x π log with
  | mk result cost =>
    rw [hscan] at hs
    simp only [onlineExtractWithScanCount, hscan] at hz
    cases result with
    | none =>
      simp only [pure_bind, mem_support_pure_iff] at hz
      subst z
      exact hs
    | some result =>
      rcases result with ⟨c₁, r₁, c₂, r₂⟩
      simp only [mem_support_bind_iff, mem_support_pure_iff] at hz
      obtain ⟨w, _, rfl⟩ := hz
      exact hs

end ScanCount

/-! ## The extractor as a program over its primitive operations -/

variable {Stmt Wit Commit Chal Resp : Type}

/-- The primitive operations of Fischlin's online extractor. Each carries its arguments, so the
handler that answers it needs no access to the proof or the log. -/
inductive OnlineExtractOp (Stmt Commit Chal Resp : Type) (ρ : ℕ) : Type
  /-- Compare two statements. -/
  | stmtEq (x x' : Stmt)
  /-- Compare two commitments. -/
  | commitEq (c c' : Commit)
  /-- Compare two repetition indices. -/
  | repEq (i j : Fin ρ)
  /-- Run the Σ-verifier on a statement, a commitment, a challenge and a response. -/
  | verify (x : Stmt) (c : Commit) (ch : Chal) (r : Resp)
  /-- Compare two challenges. -/
  | chalEq (ch ch' : Chal)
  /-- Run the Σ-extractor on two challenge-response pairs. -/
  | extract (ch₁ : Chal) (r₁ : Resp) (ch₂ : Chal) (r₂ : Resp)

/-- The interface of the extractor's primitive operations: each comparison and each verification
answers a verdict, and the Σ-extractor answers a witness. -/
@[expose, reducible] def onlineExtractSpec (Stmt Wit Commit Chal Resp : Type) (ρ : ℕ) :
    OracleSpec (OnlineExtractOp Stmt Commit Chal Resp ρ)
  | .stmtEq _ _ => Bool
  | .commitEq _ _ => Bool
  | .repEq _ _ => Bool
  | .verify _ _ _ _ => Bool
  | .chalEq _ _ => Bool
  | .extract _ _ _ _ => Wit

/-- A price for each primitive operation of the online extractor. -/
structure OnlineExtractPrices where
  /-- Comparing two statements. -/
  stmt : ℕ
  /-- Comparing two commitments. -/
  commit : ℕ
  /-- Comparing two repetition indices. -/
  rep : ℕ
  /-- One run of the Σ-verifier. -/
  verify : ℕ
  /-- Comparing two challenges. -/
  chal : ℕ
  /-- One run of the Σ-extractor. -/
  extract : ℕ

/-- The charge of a price list: each request costs the price of its operation. -/
@[expose] def OnlineExtractPrices.charge {ρ : ℕ} (p : OnlineExtractPrices) :
    OnlineExtractOp Stmt Commit Chal Resp ρ → ℕ
  | .stmtEq _ _ => p.stmt
  | .commitEq _ _ => p.commit
  | .repEq _ _ => p.rep
  | .verify _ _ _ _ => p.verify
  | .chalEq _ _ => p.chal
  | .extract _ _ _ _ => p.extract

variable {ρ : ℕ}

/-- Compare two lists of commitments entry by entry, one request per pair compared, stopping at
the first difference. -/
@[expose] def commitListEqProg :
    List Commit → List Commit → OracleComp (onlineExtractSpec Stmt Wit Commit Chal Resp ρ) Bool
  | c :: cs, c' :: cs' => do
    let same ← (onlineExtractSpec Stmt Wit Commit Chal Resp ρ).query (.commitEq c c')
    bif same then commitListEqProg cs cs' else pure false
  | [], [] => pure true
  | [], _ :: _ => pure false
  | _ :: _, [] => pure false

/-- Inspect one logged record at repetition `i`: compare its statement, its commitment list and
its repetition index with the proof's, run the Σ-verifier on its challenge and response against
the proof's commitment, and compare its challenge with the proof's. All five checks are made, and
the record yields both transcripts when every check passes and the challenges differ. -/
@[expose] def inspectRecordProg (b : ℕ) (M : Type) (x : Stmt)
    (π : FischlinProof Commit Chal Resp ρ) (comList : List Commit) (i : Fin ρ)
    (e : (_t : FischlinROInput Stmt Commit Chal Resp ρ M) × Fin (2 ^ b)) :
    OracleComp (onlineExtractSpec Stmt Wit Commit Chal Resp ρ)
      (Option (Chal × Resp × Chal × Resp)) := do
  let stmtOk ← (onlineExtractSpec Stmt Wit Commit Chal Resp ρ).query (.stmtEq e.1.stmt x)
  let comOk ← commitListEqProg e.1.comList comList
  let repOk ← (onlineExtractSpec Stmt Wit Commit Chal Resp ρ).query (.repEq e.1.rep i)
  let verifyOk ← (onlineExtractSpec Stmt Wit Commit Chal Resp ρ).query
    (.verify x (π i).1 e.1.chal e.1.resp)
  let chalSame ← (onlineExtractSpec Stmt Wit Commit Chal Resp ρ).query (.chalEq e.1.chal (π i).2.1)
  return if stmtOk && comOk && repOk && verifyOk && !chalSame then
    some ((π i).2.1, (π i).2.2, e.1.chal, e.1.resp) else none

/-- **Fischlin's online extractor as a program over its primitive operations.** For each
repetition in turn, inspect the logged records in order until one yields a second accepting
transcript at the proof's commitment, then run the Σ-extractor once on the two transcripts.
Walking the repetitions and the log and assembling the proof's commitment list are free at this
accounting boundary; every comparison, verification and extraction is a request. -/
@[expose] def onlineExtractProg (b : ℕ) (M : Type) (x : Stmt)
    (π : FischlinProof Commit Chal Resp ρ)
    (log : QueryLog (fischlinROSpec Stmt Commit Chal Resp ρ b M)) :
    OracleComp (onlineExtractSpec Stmt Wit Commit Chal Resp ρ) (Option Wit) := do
  let comList := List.ofFn fun j => (π j).1
  match ← (List.finRange ρ).findSomeM? fun i => log.findSomeM? (inspectRecordProg b M x π comList i)
  with
  | some (ch₁, r₁, ch₂, r₂) =>
    some <$> (onlineExtractSpec Stmt Wit Commit Chal Resp ρ).query (.extract ch₁ r₁ ch₂ r₂)
  | none => pure none

/-! ### Answering the requests -/

section Erasure

variable [DecidableEq Stmt] [DecidableEq Commit] [DecidableEq Chal]

/-- Answer the extractor's operations by the actual comparisons and the Σ-protocol's verifier
and extractor. -/
@[expose, simps -isSimp] def onlineExtractImpl {PrvState : Type} {rel : Stmt → Wit → Bool}
    (σ : SigmaProtocol ProbComp Stmt Wit Commit PrvState Chal Resp rel) :
    QueryImpl (onlineExtractSpec Stmt Wit Commit Chal Resp ρ) ProbComp where
  toFun
  | .stmtEq x x' => pure (x == x')
  | .commitEq c c' => pure (c == c')
  | .repEq i j => pure (i == j)
  | .verify x c ch r => pure (σ.verify x c ch r)
  | .chalEq ch ch' => pure (ch == ch')
  | .extract ch₁ r₁ ch₂ r₂ => σ.extract ch₁ r₁ ch₂ r₂

variable {PrvState : Type} {rel : Stmt → Wit → Bool}
  (σ : SigmaProtocol ProbComp Stmt Wit Commit PrvState Chal Resp rel)

/-- Simulation commutes with the monadic first-match search. -/
private theorem simulateQ_findSomeM? {ι : Type} {spec : OracleSpec ι} {α β : Type}
    (impl : QueryImpl spec ProbComp) (f : α → OracleComp spec (Option β)) (l : List α) :
    simulateQ impl (l.findSomeM? f) = l.findSomeM? fun a => simulateQ impl (f a) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.findSomeM?_cons, simulateQ_bind]
    refine bind_congr fun r => ?_
    cases r <;> simp [ih]

private theorem simulateQ_commitListEqProg (l l' : List Commit) :
    simulateQ (onlineExtractImpl (ρ := ρ) σ) (commitListEqProg l l') = pure (decide (l = l')) := by
  induction l generalizing l' with
  | nil => cases l' <;> simp [commitListEqProg]
  | cons c cs ih =>
    cases l' with
    | nil => simp [commitListEqProg]
    | cons c' cs' =>
      simp only [commitListEqProg, simulateQ_bind, simulateQ_spec_query]
      change (pure (c == c') : ProbComp Bool) >>= _ = _
      by_cases h : c = c'
      · subst h
        rw [beq_self_eq_true]
        change simulateQ (onlineExtractImpl σ) (commitListEqProg cs cs') = _
        simp [ih]
      · rw [show (c == c') = false by simpa using h]
        change (pure false : ProbComp Bool) = _
        simp [h]

private theorem simulateQ_inspectRecordProg (b : ℕ) (M : Type) (x : Stmt)
    (π : FischlinProof Commit Chal Resp ρ) (comList : List Commit) (i : Fin ρ)
    (e : (_t : FischlinROInput Stmt Commit Chal Resp ρ M) × Fin (2 ^ b)) :
    simulateQ (onlineExtractImpl σ) (inspectRecordProg b M x π comList i e) =
      pure (if e.1.stmt == x && e.1.comList == comList && e.1.rep == i &&
          σ.verify x (π i).1 e.1.chal e.1.resp && decide (e.1.chal ≠ (π i).2.1) then
        some ((π i).2.1, (π i).2.2, e.1.chal, e.1.resp) else none) := by
  simp only [inspectRecordProg, simulateQ_bind, simulateQ_spec_query, simulateQ_pure,
    simulateQ_commitListEqProg]
  change ((pure (e.1.stmt == x) : ProbComp Bool) >>= fun stmtOk =>
    (pure (decide (e.1.comList = comList)) : ProbComp Bool) >>= fun comOk =>
    (pure (e.1.rep == i) : ProbComp Bool) >>= fun repOk =>
    (pure (σ.verify x (π i).1 e.1.chal e.1.resp) : ProbComp Bool) >>= fun verifyOk =>
    (pure (e.1.chal == (π i).2.1) : ProbComp Bool) >>= fun chalSame => _) = _
  simp only [pure_bind, decide_not]
  congr 2
  simp [beq_eq_decide]

/-- **Erasure.** Answering the requests by the actual comparisons and the Σ-protocol's verifier
and extractor gives back `onlineExtract`, failure branch included. -/
theorem simulateQ_onlineExtractImpl_onlineExtractProg (b : ℕ) (M : Type) (x : Stmt)
    (π : FischlinProof Commit Chal Resp ρ)
    (log : QueryLog (fischlinROSpec Stmt Commit Chal Resp ρ b M)) :
    simulateQ (onlineExtractImpl σ) (onlineExtractProg b M x π log) =
      onlineExtract σ ρ b M x π log := by
  rw [onlineExtract_eq_match]
  simp only [onlineExtractProg, simulateQ_bind, simulateQ_findSomeM?,
    simulateQ_inspectRecordProg, List.findSomeM?_pure, fischlinFindWitness, pure_bind]
  generalize List.findSome? _ (List.finRange ρ) = r
  rcases r with _ | ⟨ch₁, r₁, ch₂, r₂⟩
  · rfl
  · simp only [simulateQ_map, simulateQ_spec_query]
    rfl

end Erasure

/-! ### Running time -/

section RunningTime

open PFunctor.FreeM

/-- One request costs its charge. -/
private theorem isChargeBound_query {ι : Type} {spec : OracleSpec ι} (c : ι → ℕ) (t : ι) :
    IsChargeBound (liftM (spec.query t) : OracleComp spec (spec.Range t)) c (c t) :=
  ⟨(zero_add _).le, fun _ => (zero_add _).le⟩

/-- A first-match search whose every step stays within `K` stays within `K` per element. -/
private theorem isChargeBound_findSomeM? {ι : Type} {spec : OracleSpec ι} {α β : Type}
    (c : ι → ℕ) {f : α → OracleComp spec (Option β)} {K : ℕ} (hf : ∀ a, IsChargeBound (f a) c K)
    (l : List α) : IsChargeBound (l.findSomeM? f) c (l.length * K) := by
  induction l with
  | nil =>
    rw [List.findSomeM?_nil]
    exact isChargeBound_pure (P := spec.toPFunctor) (c := c) (none : Option β)
  | cons a l ih =>
    rw [List.findSomeM?_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
    refine (hf a).bind fun r => ?_
    cases r with
    | none => exact ih
    | some _ => exact isChargeBound_pure _

private theorem commitListEqProg_isChargeBound (p : OnlineExtractPrices) (l l' : List Commit) :
    IsChargeBound (commitListEqProg (Stmt := Stmt) (Wit := Wit) (Chal := Chal) (Resp := Resp)
      (ρ := ρ) l l') p.charge (l'.length * p.commit) := by
  induction l generalizing l' with
  | nil => cases l' <;> exact isChargeBound_pure _
  | cons c cs ih =>
    cases l' with
    | nil => exact isChargeBound_pure _
    | cons c' cs' =>
      rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
      refine (isChargeBound_query p.charge (OnlineExtractOp.commitEq c c')).bind fun same => ?_
      cases same
      · exact isChargeBound_pure _
      · exact ih cs'

private theorem inspectRecordProg_isChargeBound (p : OnlineExtractPrices) (b : ℕ) (M : Type)
    (x : Stmt) (π : FischlinProof Commit Chal Resp ρ) (comList : List Commit) (i : Fin ρ)
    (e : (_t : FischlinROInput Stmt Commit Chal Resp ρ M) × Fin (2 ^ b)) :
    IsChargeBound (inspectRecordProg (Wit := Wit) b M x π comList i e) p.charge
      (p.stmt + comList.length * p.commit + p.rep + p.verify + p.chal) := by
  refine (?_ : IsChargeBound _ _
    (p.stmt + (comList.length * p.commit + (p.rep + (p.verify + (p.chal + 0)))))).mono (by omega)
  refine (isChargeBound_query p.charge (OnlineExtractOp.stmtEq e.1.stmt x)).bind fun _ => ?_
  refine (commitListEqProg_isChargeBound p e.1.comList comList).bind fun _ => ?_
  refine (isChargeBound_query p.charge (OnlineExtractOp.repEq e.1.rep i)).bind fun _ => ?_
  refine (isChargeBound_query p.charge
    (OnlineExtractOp.verify (Resp := Resp) x (π i).1 e.1.chal e.1.resp)).bind fun _ => ?_
  refine (isChargeBound_query p.charge (OnlineExtractOp.chalEq e.1.chal (π i).2.1)).bind fun _ => ?_
  exact isChargeBound_pure _

/-- **Running time of the online extractor.** Under a price list `p`, inspecting one record costs
`p.stmt + ρ * p.commit + p.rep + p.verify + p.chal`: the statement, at most `ρ` commitment
comparisons against the proof's `ρ` commitments, the repetition index, one Σ-verifier run and the
challenge. The extractor inspects each record at most once per repetition and runs the
Σ-extractor at most once, so it runs within `ρ · |log|` inspections plus `p.extract`. The bound is
quadratic in `ρ` through the commitment comparisons. -/
theorem onlineExtractProg_isChargeBound (p : OnlineExtractPrices) (b : ℕ) (M : Type) (x : Stmt)
    (π : FischlinProof Commit Chal Resp ρ)
    (log : QueryLog (fischlinROSpec Stmt Commit Chal Resp ρ b M)) :
    IsChargeBound (onlineExtractProg (Wit := Wit) b M x π log) p.charge
      (ρ * log.length * (p.stmt + ρ * p.commit + p.rep + p.verify + p.chal) + p.extract) := by
  have hscan := isChargeBound_findSomeM? p.charge (fun i => isChargeBound_findSomeM? p.charge
    (fun e => inspectRecordProg_isChargeBound (Wit := Wit) p b M x π
      (List.ofFn fun j => (π j).1) i e) log) (List.finRange ρ)
  rw [List.length_finRange, List.length_ofFn, ← Nat.mul_assoc] at hscan
  refine hscan.bind fun r => ?_
  rcases r with _ | ⟨ch₁, r₁, ch₂, r₂⟩
  · exact isChargeBound_pure _
  · exact (isChargeBound_map_iff' _ _).2
      (isChargeBound_query p.charge (OnlineExtractOp.extract (Stmt := Stmt) ch₁ r₁ ch₂ r₂))

end RunningTime

end Fischlin
