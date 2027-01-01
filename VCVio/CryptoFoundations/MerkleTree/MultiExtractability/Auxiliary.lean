/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.CryptoFoundations.MerkleTree.MultiExtractability.MoveBound

/-!
# Stateful auxiliary queries in the randomized checkpoint game

The auxiliary implementation runs in the same syntax as ordinary adversarial
queries. It has its own state and can consult public snapshots. The lazy hash
table is installed only after inlining, so even a repeated auxiliary read enters
the ordered log and consumes a unit of the global hash budget.
-/

public section

namespace MerkleTreeMultiExtractability

open OracleSpec OracleComp OracleComp.RandomizedPrefix

variable {Cfg D Address Y σ ι : Type} {config : Configuration Cfg Address}
  {aux : OracleSpec ι}

/-- The handler sees the extractor history at entry to the move. It may track
further observations in its private state. -/
structure AuxiliaryAdversary (D Y σ : Type) (config : Configuration Cfg Address)
    (aux : OracleSpec ι) where
  /-- Private memory of the strategy, separate from the handler state. -/
  State : Type
  /-- Initial strategy state. -/
  initial : State
  /-- Initial state of the auxiliary handler. -/
  initialAux : σ
  /-- Interpret auxiliary calls with access to the history at the start of the phase. -/
  handler : ExtractorState Cfg D Address Y config →
    QueryImpl aux (StateT σ (OracleComp (Spec D Y)))
  /-- Issue base and auxiliary requests before choosing the new roots. -/
  move : ℕ → State → ExtractorState Cfg D Address Y config →
    OracleComp (Spec D Y + aux) (Move Cfg Y State)
  /-- Produce claims with access to the same auxiliary interface. -/
  opening : State → ExtractorState Cfg D Address Y config →
    OracleComp (Spec D Y + aux) (List (OpeningClaim D Y config))

namespace AuxiliaryAdversary

variable (A : AuxiliaryAdversary D Y σ config aux)

/-- Forward the two base operations and inline each auxiliary operation. -/
@[expose] def expand {X : Type} (s : ExtractorState Cfg D Address Y config)
    (p : OracleComp (Spec D Y + aux) X) (u : σ) : Program D Y (X × σ) :=
  (simulateQ (QueryImpl.ofLift (Spec D Y) (StateT σ (OracleComp (Spec D Y))) +
    A.handler s) p).run u

/-- Carry the auxiliary state through every move and the terminal opening. -/
@[expose] def inline : MoveAdversary D Y config where
  State := A.State × σ
  initial := (A.initial, A.initialAux)
  move i u s := (fun z => ⟨z.1.roots, (z.1.next, z.2), z.1.stop⟩) <$>
    A.expand s (A.move i u.1 s) u.2
  opening u s := Prod.fst <$> A.expand s (A.opening u.1 s) u.2

/-- A primitive auxiliary request contributes exactly its implementation. -/
theorem expand_aux (s : ExtractorState Cfg D Address Y config) (t : ι) (u : σ) :
    A.expand s (liftM ((Spec D Y + aux).query (.inr t))) u =
      ((A.handler s) t).run u := by
  rw [expand, simulateQ_spec_query]
  rfl

/-- Every frozen root sees the prior log followed by the entire ordered log of
the expanded move. The next phase starts at the resulting cache. -/
theorem freeze_history [DecidableEq D] [SampleableType Y] {X : Type}
    (i : ℕ) (u : A.inline.State) (s : ExtractorState Cfg D Address Y config)
    (k : Move Cfg Y A.inline.State → ExtractorState Cfg D Address Y config → Program D Y X)
    (cache : Cache D Y) :
    run (logged (A.inline.move i u s) (fun out l => k out (s.freeze l out.roots))
      s.cumulativeLog) cache =
    randomOracleLoggedRun (A.inline.move i u s) cache >>= fun z =>
      run (k z.1.1 (s.freeze (s.cumulativeLog ++ z.1.2) z.1.1.roots)) z.2 :=
  run_logged _ _ _ _

/-- Charge after expansion, including repeated reads from the same auxiliary call. -/
theorem rom_bound [DecidableEq D] [SampleableType Y] [DecidableEq Address] [DecidableEq Y]
    (model : MerkleTreeExtractability.NodeQueryModel D Address Y)
    (rounds N c V q : ℕ) (h : A.inline.Bounded rounds N c V q) :
    Pr{let z ← run (A.inline.inner model rounds) ∅}[
      Transcript.HasAnyCheckpointExtractionDisagreement model z] ≤
      ((q.choose 2 + min N (2 * q + c) * (q + V) : ℕ) : ENNReal) * (Nat.card Y : ENNReal)⁻¹ :=
  A.inline.rom_bound_closed model N c V rounds q h

end AuxiliaryAdversary

end MerkleTreeMultiExtractability
