/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.Adversary
public import HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.Hybrid
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.Adversary
import HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Tables.Signer
import VCVio.Quantum.Oracle.DeterministicCalls

/-!
# The wire adversary on a fixed canonical oracle

The split-port and shared-table interpretations of the adversary agree on its forgery,
ordered signing log, and final workspace. Basis reads and coherent queries use one
table, and the signing continuation receives the original wire reply.
-/

public section

open Quantum OracleComp OracleSpec

namespace SLHDSA.SHAKE128s.CanonicalOverlay

open QuantumGame

section WireRuntime

/-- The full table serves coherent and basis reads. A signing response records its digest draw
alongside the returned bytes while the program continuation receives only the bytes. -/
noncomputable abbrev fullWireRuntime {B : ℕ} (H : Bytes → HashOutput)
    (sign : Message → SigningResult) : QuantumRuntime (referenceSpec (QuantumGame.Address B)) :=
  tableRuntime QuantumGame.Address.bytes H sign

variable {B : ℕ} {E : QReg} (H : Bytes → HashOutput) (sign : Message → SigningResult)

private theorem fullWire_step_direct :
    (fullWireRuntime (B := B) H sign).step (.inl ()) =
      (SubInstrument.relabel ((oracleEquiv (ForsCoverage.bitsEquiv ∘ H ∘
        QuantumGame.Address.bytes (B := B))).prodCongr (Equiv.refl Unit))).bind
          (fun _ => SubInstrument.pure ()) := by
  let table := ForsCoverage.bitsEquiv ∘ H ∘ QuantumGame.Address.bytes (B := B)
  have gate : oracleQuery table = SubInstrument.relabel (oracleEquiv table) := by
    apply DSubInstrument.ext
    funext r
    rw [branch_oracleQuery_apply, SubInstrument.branch_relabel]
    rfl
  simp only [fullWireRuntime]
  change (oracleQuery table).frame Unit = _
  rw [gate, SubInstrument.frame_relabel]
  have h := SubInstrument.bind_pure
    (SubInstrument.relabel ((oracleEquiv (ForsCoverage.bitsEquiv ∘ H ∘
      QuantumGame.Address.bytes (B := B))).prodCongr (Equiv.refl Unit)))
  exact h.symm

private theorem run_fullWire_read (a : QuantumGame.Address B) :
    (fullWireRuntime H sign).run₂ .instruments
      (QComp.callBasis (spec := referenceSpec (QuantumGame.Address B)) (.inl ())
        (QReg.of (Workspace B E)) (a, 0) (fun out _ => answerBits.symm out.2)) =
      SubInstrument.pure (Bridge.answerEquiv (H a.bytes)) := by
  let f := oracleEquiv (ForsCoverage.bitsEquiv ∘ H ∘ QuantumGame.Address.bytes (B := B))
  rw [QComp.run₂_callBasis_of_relabel (spec := referenceSpec (QuantumGame.Address B))
    (fullWireRuntime (B := B) H sign) (.inl ()) (QReg.of (Workspace B E)) (a, 0) f ()
    (fullWire_step_direct H sign)]
  change SubInstrument.pure (answerBits.symm (0 + ForsCoverage.bitsEquiv (H a.bytes))) = _
  simp [answerBits]

private theorem run_fullWire_sign (msg : Message) :
    (fullWireRuntime (B := B) H sign).run₂ .instruments
      (QComp.callBasis (spec := referenceSpec (QuantumGame.Address B)) (.inr msg)
        (QReg.of (Workspace B E)) () (fun _ r => r.2)) =
      SubInstrument.pure (sign msg).2 := by
  apply QComp.run₂_callBasis_of_relabel (spec := referenceSpec (QuantumGame.Address B))
    (fullWireRuntime (B := B) H sign) (.inr msg) (QReg.of (Workspace B E)) ()
      (Equiv.refl Unit) (sign msg)
  change SubInstrument.pure (sign msg) = (SubInstrument.relabel
    ((Equiv.refl Unit).prodCongr (Equiv.refl Unit))).bind (fun _ => SubInstrument.pure (sign msg))
  rw [show (Equiv.refl Unit).prodCongr (Equiv.refl Unit) = Equiv.refl _ by ext x,
    SubInstrument.relabel_refl, SubInstrument.pure_bind]

private theorem run_fullWire_gate :
    (fullWireRuntime (B := B) H sign).run₂ .instruments
      ((QuantumComp₂.query (spec := referenceSpec (QuantumGame.Address B))
        (A := QReg.of (Workspace B E)) (.inl ()) E (exposeWire B E)).bind fun _ =>
        QComp.act (B := QReg.of (Workspace B E)) (SubInstrument.relabel (exposeWire B E).symm)) =
      ((SubInstrument.relabel (queryPerm (Bridge.answerEquiv ∘ H ∘
        QuantumGame.Address.bytes))).frame E).frame Unit := by
  let R := fullWireRuntime (B := B) H sign
  let perm := oracleEquiv (ForsCoverage.bitsEquiv ∘ H ∘ QuantumGame.Address.bytes (B := B))
  have hgate := R.run₂_queryBind_relabel_of_step (A := QReg.of (Workspace B E)) (.inl ()) E
    (QReg.of (Workspace B E)) (exposeWire B E) (exposeWire B E).symm
    (perm.prodCongr (Equiv.refl Unit)) () (fullWire_step_direct H sign)
  refine hgate.trans ?_
  let : DecidableEq (Workspace B E × Unit) :=
    @instDecidableEqProd (Workspace B E) Unit
      (@instDecidableEqProd (QuantumGame.Address B × FIPS205.Answer) E
        inferInstance E.decEq) inferInstance
  rw [SubInstrument.frame_relabel, SubInstrument.frame_relabel]
  let W := QReg.of (Workspace B E)
  let : DecidableEq (W × R.D) := @instDecidableEqProd W R.D W.decEq R.D.decEq
  exact congrArg SubInstrument.relabel
    (QuantumRuntime.framed_queryPerm_eq_of_intertwines (D := Unit) (exposeWire B E) perm
      ((queryPerm (Bridge.answerEquiv ∘ H ∘ QuantumGame.Address.bytes)).prodCongr (Equiv.refl E))
      (exposeWire_queryPerm (H ∘ QuantumGame.Address.bytes)))

end WireRuntime

variable {B : ℕ} {E : QReg}
  {PK SK : Type} (scheme : Game.ExternalScheme FIPS205.Answer PK SK) (sk : SK)
  (H : Bytes → HashOutput) (sign : Message → SigningResult)

private abbrev blockResult {α : Type} (z : (α × Game.Counts) × Game.SigningLog) :
    α × Game.SigningLog := (z.1.1, z.2)

private theorem run_fullWire_block {α : Type}
    (hsign : ∀ msg, simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn (Bridge.answerEquiv ∘ H)))
      (scheme.sign sk msg) = pure (sign msg).2)
    (p : OracleComp (Game.World FIPS205.Answer + Game.SigningSpec) α) (fits : Fits B p)
    (log : Game.SigningLog) :
    (fullWireRuntime (B := B) H sign).run₂ .instruments (block E p fits log) =
      (fullWireRuntime (B := B) H sign).run₂ .instruments
        ((do
          let z ← simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn (Bridge.answerEquiv ∘ H)))
            (Game.runPhase scheme sk p log)
          pure (blockResult z)).toQuantumAt
          (QComp.coinImpl _ (QReg.of (Workspace B E)))) := by
  induction p using OracleComp.inductionOn generalizing log with
  | pure a => simp [block, Game.runPhase_pure, toQuantumAt_pure]
  | query_bind t k ih =>
    let W := QReg.of (Workspace B E)
    let coins := QComp.coinImpl (referenceSpec (QuantumGame.Address B)) W
    have hstep (f : Game.Counts → Game.Counts) (z : (α × Game.Counts) × Game.SigningLog) :
        blockResult ((z.1.1, f z.1.2), z.2) = blockResult z := rfl
    rcases t with (n | raw) | msg
    · rw [Game.runPhase_query_bind_world]
      have hl := ((allQueriesSatisfy_query_bind_iff ..).mp fits).2
      have hL : block E _ fits log = (coins n).bind (fun a => block E (k a) (hl a) log) := rfl
      rw [hL, QuantumRuntime.run₂_bind]
      have hq : simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn (Bridge.answerEquiv ∘ H)))
          (query (spec := Game.World FIPS205.Answer) (.inl n)) =
        (liftM (unifSpec.query n) : ProbComp _) := rfl
      simp only [simulateQ_bind, hq, simulateQ_pure, bind_assoc, pure_bind, hstep]
      rw [toQuantumAt_query_bind, QuantumRuntime.run₂_bind]
      congr 1
      funext a
      exact ih a (hl a) log
    · rw [Game.runPhase_query_bind_world]
      have hall := (allQueriesSatisfy_query_bind_iff ..).mp fits
      let a := (QuantumGame.Address.exists_bytes (B := B) raw hall.1).choose
      have ha := (QuantumGame.Address.exists_bytes (B := B) raw hall.1).choose_spec
      have hL : block E _ fits log =
          (QComp.callBasis (spec := referenceSpec (QuantumGame.Address B)) (.inl ())
            W (a, 0) (fun out _ => answerBits.symm out.2)).bind
              (fun bytes => block E (k bytes) (hall.2 bytes) log) := rfl
      rw [hL, QuantumRuntime.run₂_bind, run_fullWire_read, SubInstrument.pure_bind]
      have hq : simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn (Bridge.answerEquiv ∘ H)))
          (query (spec := Game.World FIPS205.Answer) (.inr raw)) =
        pure (Bridge.answerEquiv (H raw)) := rfl
      simp only [simulateQ_bind, hq, simulateQ_pure, bind_assoc, pure_bind, hstep]
      change a.bytes = raw at ha
      simp only [ha]
      exact ih _ _ _
    · rw [Game.runPhase_query_bind_sign]
      have hall := (allQueriesSatisfy_query_bind_iff ..).mp fits
      have hL : block E _ fits log =
          (QComp.callBasis (spec := referenceSpec (QuantumGame.Address B)) (.inr msg)
            W () (fun _ r => r.2)).bind
              (fun sig => block E (k sig) (hall.2 sig) (log ++ [⟨msg, sig⟩])) := rfl
      rw [hL, QuantumRuntime.run₂_bind, run_fullWire_sign, SubInstrument.pure_bind]
      simp only [simulateQ_bind, hsign, simulateQ_pure, bind_assoc, pure_bind, hstep]
      exact ih _ _ _

/-- Evaluate source adversary syntax against one fixed table. The classical handler is
the ordinary wire-game signing phase, observed at its returned value and ordered log. -/
noncomputable def fixedWireAdversary : Program B E → Game.SigningLog →
    QComp (referenceSpec (QuantumGame.Address B)) (QReg.of (Workspace B E))
      (QReg.of (Workspace B E)) (Game.Forgery × Game.SigningLog)
  | .finish g, log => pure (g, log)
  | .block calls _ next, log => do
    let z ← (simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn (Bridge.answerEquiv ∘ H)))
      (Game.runPhase scheme sk calls log)).toQuantumAt (QComp.coinImpl _ _)
    fixedWireAdversary (next z.1.1) z.2
  | .hash next, log => do
    let _ ← QComp.act ((SubInstrument.relabel
      (queryPerm (Bridge.answerEquiv ∘ H ∘ QuantumGame.Address.bytes))).frame E)
    fixedWireAdversary next log
  | .act op next, log => QComp.act op >>= fun b => fixedWireAdversary (next b) log

/-- Splitting coherent queries and signing requests into separate ports preserves the complete
instrument for the forgery and ordered wire signing log, including the unnormalized workspace,
when the signing port returns the fixed-table wire replies. -/
theorem run_wireProgram_eq_fixedWireAdversary
    (hsign : ∀ msg, simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn (Bridge.answerEquiv ∘ H)))
      (scheme.sign sk msg) = pure (sign msg).2)
    (p : Program B E) (log : Game.SigningLog) :
    (fullWireRuntime (B := B) H sign).run₂ .instruments (wireProgram p log) =
      (fullWireRuntime (B := B) H sign).run₂ .instruments
        (fixedWireAdversary scheme sk H p log) := by
  induction p generalizing log with
  | finish g => rfl
  | block calls fits next ih =>
    rw [wireProgram, fixedWireAdversary]
    change (fullWireRuntime (B := B) H sign).run₂ .instruments ((block E calls fits log).bind _) =
      (fullWireRuntime (B := B) H sign).run₂ .instruments
        (((simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn (Bridge.answerEquiv ∘ H)))
          (Game.runPhase scheme sk calls log)).toQuantumAt (QComp.coinImpl _ _)).bind _)
    rw [QuantumRuntime.run₂_bind, QuantumRuntime.run₂_bind,
      run_fullWire_block scheme sk H sign hsign]
    have hmono {α β : Type} (t : ProbComp α) (f : α → β)
        (W : QReg) :
        (t >>= fun a => pure (f a)).toQuantumAt
          (QComp.coinImpl (referenceSpec (QuantumGame.Address B)) W) =
        (t.toQuantumAt (QComp.coinImpl (referenceSpec (QuantumGame.Address B)) W)).bind
          (fun a => QuantumComp₂.pure (f a)) := by
      simp only [toQuantumAt, simulateQ_bind, simulateQ_pure]
      rfl
    rw [hmono, QuantumRuntime.run₂_bind, SubInstrument.bind_assoc]
    congr 1
    funext z
    rw [QuantumRuntime.run₂_pure, SubInstrument.pure_bind, ih]
  | hash next ih =>
    rw [wireProgram, fixedWireAdversary, ← QuantumComp₂.bind_assoc]
    let R := fullWireRuntime (B := B) H sign
    let gate := (SubInstrument.relabel (queryPerm (B := B) (Bridge.answerEquiv ∘ H ∘
      QuantumGame.Address.bytes))).frame E
    let W := QReg.of (Workspace B E)
    change _ = R.run₂ .instruments ((QComp.act (A := W) (B := W) gate).bind _)
    rw [QuantumRuntime.run₂_bind]
    erw [run_fullWire_gate (B := B) (E := E) H sign]
    rw [QuantumRuntime.run₂_bind, QuantumRuntime.run₂_act, SubInstrument.bind_pure]
    exact congrArg _ (funext fun _ => ih log)
  | act op next ih =>
    rw [wireProgram, fixedWireAdversary]
    let R := fullWireRuntime (B := B) H sign
    let W := QReg.of (Workspace B E)
    change R.run₂ .instruments ((QComp.act (A := W) (B := W) op).bind _) =
      R.run₂ .instruments ((QComp.act (A := W) (B := W) op).bind _)
    rw [QuantumRuntime.run₂_bind, QuantumRuntime.run₂_bind]
    exact congrArg _ (funext fun b => ih b log)

/-- With the memo read from the full table's `PRF_msg` slice, forgetting the analysis
ledger gives the stock wire adversary's instrument at the canonical secret key. -/
theorem fullTerminal_wireProgram_eq_fixedStock (setup : Setup)
    (base : Bytes → HashOutput) (memo : Bytes → Digest)
    (hmemo : ∀ frame,
      memo frame = Hashing.truncate
        (full setup base (Hashing.randomizerInput setup.prf setup.publicSeed frame)))
    (p : Program B E) (log : Game.SigningLog) (served : List HashOutput) :
    let table := full setup base
    let R := fullWireRuntime (B := B) table (signingResult memo setup table)
    let terminal := fullTerminal QuantumGame.Address.bytes base memo setup .instruments
      (wireProgram p log) served
    let leaves := QuantumComp₂.leafEquiv (QReg.of (Workspace B E))
      (Game.Forgery × Game.SigningLog)
    (terminal.bind (fun b => DSubInstrument.ret (fun z => z.1 × Unit) b.2)).comap
      leaves leaves.injective =
    R.run₂ .instruments
      (fixedWireAdversary FIPS205.scheme (Bridge.skMap setup.sk) table p log) := by
  dsimp only
  rw [bind_fullTerminal_ret_eq_run QuantumGame.Address.bytes base memo setup
    .instruments (wireProgram p log) served]
  exact run_wireProgram_eq_fixedWireAdversary FIPS205.scheme (Bridge.skMap setup.sk)
    (full setup base) (signingResult memo setup (full setup base))
    (fun msg => wireSign_full_eq_assemble setup base memo msg hmemo) p log

end SLHDSA.SHAKE128s.CanonicalOverlay
