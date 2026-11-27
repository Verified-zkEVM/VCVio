/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Game
public import HashSig.SLHDSA.SHAKE128s.Quantum.CoverageRepeat
public import HashSig.SLHDSA.SHAKE128s.Quantum.ForsSigningState
import all HashSig.SLHDSA.SHAKE128s.Quantum.Game

/-!
# Basis readout across signing

A program queries one raw address coherently, signs, reads the same address classically
and measures its retained answer register. Both ways of passing the answer to an arbitrary
continuation have the same joint law, from every initial cache.
-/

public section

open Quantum OracleComp OracleSpec
open scoped ENNReal

namespace SLHDSA.SHAKE128s.QuantumGame

variable {B : ℕ} {E PK SK : Type} [Fintype E] [DecidableEq E]

private noncomputable def measureAnswer : SubInstrument (Workspace B E) (Workspace B E)
    (Fin (Fintype.card FIPS205.Answer)) :=
  DSubInstrument.classical (fun w => Fintype.equivFin _ w.1.2) (fun w => w)

private theorem eval_measureAnswer (scheme : Game.ExternalScheme FIPS205.Answer PK SK)
    (keys : SK × PK) (kg : ℕ) (f : Result → ℝ≥0∞) (hf : ∀ z, f z ≤ 1)
    (next : FIPS205.Answer → Program B E) (c : Cache) (log : Game.SigningLog)
    (k : Game.Counts) (t : ℕ) (w : Workspace B E) :
    (Program.act measureAnswer (fun i => next ((Fintype.equivFin _).symm i))).eval
        scheme keys kg f c log k t (SubState.basis w) =
      (next w.1.2).eval scheme keys kg f c log k t (SubState.basis w) := by
  classical
  rw [Program.eval, Finset.sum_eq_single (Fintype.equivFin _ w.1.2)]
  · congr 1
    · simp
    · exact SubState.ext (by simp [measureAnswer, DSubInstrument.branch_classical_basis])
  · intro i _ hi
    apply le_antisymm _ bot_le
    refine (Program.eval_le_trace _ _ _ _ hf _ _ _ _ _ _).trans ?_
    simp [measureAnswer, DSubInstrument.branch_classical_basis, Ne.symm hi]
  · simp

private def directRead (x : Address B) (next : FIPS205.Answer → Program B E) : Program B E :=
  .block (liftM ((Game.World FIPS205.Answer + Game.SigningSpec).query (.inl (.inr x.bytes))))
    (by apply (allQueriesSatisfy_query_iff ..).2; simpa [Address.bytes] using x.1.isLt) next

/-- Query a basis address, sign, reread that address and measure the saved answer.
The continuation receives the signing response, the classical answer and the measured answer. -/
noncomputable def basisReadAcrossSign (x : Address B) (m : Message)
    (next : Option Bytes → FIPS205.Answer → FIPS205.Answer → Program B E) : Program B E :=
  .hash (.sign m fun sig => directRead x fun y =>
    .act measureAnswer fun i => next sig y ((Fintype.equivFin _).symm i))

private abbrev Raw := Game.World FIPS205.Answer

private def rawRead (x : Address B) : OracleComp Raw FIPS205.Answer :=
  liftM (Raw.query (.inr x.bytes))

private theorem eval_directRead (scheme : Game.ExternalScheme FIPS205.Answer PK SK)
    (keys : SK × PK) (kg : ℕ) (f : Result → ℝ≥0∞)
    (x : Address B) (next : FIPS205.Answer → Program B E) (c : Cache) (log : Game.SigningLog)
    (k : Game.Counts) (t : ℕ) (ρ : SubState (Workspace B E)) :
    (directRead x next).eval scheme keys kg f c log k t ρ =
      observe c (rawRead x) fun y d =>
        (next y).eval scheme keys kg f d log (k + Game.Counts.single .hash 1) (t + 1) ρ := by
  simp only [directRead, Program.eval, Game.runPhase_query_world, map_eq_bind_pure_comp,
    countHashes_bind, countHashes_pure, observe_bind, observe_pure, Function.comp_apply]
  have count : Game.countAllHashes (rawRead x) =
      (rawRead x >>= fun y => pure (y, 1)) := by
    simp [Game.countAllHashes, rawRead, addCostOracle,
      QueryImpl.withAddCost, QueryImpl.withCost, map_eq_bind_pure_comp]
    rfl
  change observe c (Game.countAllHashes (rawRead x)) _ = _
  rw [count, observe_bind]
  simp only [observe_pure]
  rfl

private noncomputable def readPair {α : Type} (x : Address B) (middle : OracleComp Raw α) :
    OracleComp Raw ((FIPS205.Answer × α) × FIPS205.Answer) := do
  let H ← readWindow B
  let z ← middle
  let y ← rawRead x
  return ((H x, z), y)

private theorem readPair_agrees {α : Type} (x : Address B) (middle : OracleComp Raw α)
    (c : Cache) (r : (FIPS205.Answer × α) × FIPS205.Answer) (d : Cache)
    (hr : (r, d) ∈ support ((simulateQ (RandomOracleModel.impl _ _) (readPair x middle)).run c)) :
    r.1.1 = r.2 := by
  obtain ⟨H, _, h⟩ := (exists_agreesWithFn_mem_support_simulateQ_unifFwdAnswerImpl_iff
    (readPair x middle) c r).2 ⟨d, hr⟩
  change r ∈ support (simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn (fun t => H t))) _) at h
  simp only [readPair, simulateQ_bind, readWindow_fixed, pure_bind, rawRead,
    simulateQ_spec_query, simulateQ_pure] at h
  obtain ⟨z, _, hz⟩ := mem_support_bind_peel _ _ h
  change r ∈ support ((pure (H x.bytes) : ProbComp _) >>= _) at hz
  rw [pure_bind] at hz
  obtain rfl := eq_of_mem_support_pure _ hz
  rfl

/-- Every observation bounded by one has identical weight when the measured register
or the classical reread supplies the last argument to the continuation. The log, source
counts, and retained basis state pass through the same signing call in both programs. -/
theorem basisReadAcrossSign_agrees (scheme : Game.ExternalScheme FIPS205.Answer PK SK)
    (keys : SK × PK) (kg : ℕ) (f : Result → ℝ≥0∞) (hf : ∀ z, f z ≤ 1)
    (x : Address B) (e : E) (m : Message)
    (next : Option Bytes → FIPS205.Answer → FIPS205.Answer → Program B E)
    (c : Cache) (log : Game.SigningLog) (k : Game.Counts) (t : ℕ) :
    (basisReadAcrossSign x m next).eval scheme keys kg f c log k t
        (SubState.basis ((x, Vector.replicate _ 0), e)) =
      (basisReadAcrossSign x m (fun s y _ => next s y y)).eval scheme keys kg f c log k t
        (SubState.basis ((x, Vector.replicate _ 0), e)) := by
  classical
  have gate (H : Address B → FIPS205.Answer) :
      ((SubInstrument.relabel (queryPerm H)).frame E).post
        (SubState.basis ((x, Vector.replicate _ 0), e)) () = SubState.basis ((x, H x), e) := by
    rw [SubInstrument.frame_relabel, SubInstrument.post_relabel_basis]
    have hx : xorAnswer (Vector.replicate _ 0) (H x) = H x := by
      ext i hi
      simp [xorAnswer]
    change SubState.basis ((x, xorAnswer _ _), e) = _
    rw [hx]
  let middle := Game.countAllHashes (scheme.sign keys.1 m)
  let score (n : Option Bytes → FIPS205.Answer → FIPS205.Answer → Program B E)
      (r : (FIPS205.Answer × (Option Bytes × ℕ)) × FIPS205.Answer) (d : Cache) :=
    (n r.1.2.1 r.2 r.1.1).eval scheme keys kg f d (log ++ [⟨m, r.1.2.1⟩])
      (k + Game.Counts.single .hash 1 + Game.Counts.single .signing 1 + Game.Counts.single .hash 1)
      (t + 1 + r.1.2.2 + 1) (SubState.basis ((x, r.1.1), e))
  have fold (n : Option Bytes → FIPS205.Answer → FIPS205.Answer → Program B E) :
      (basisReadAcrossSign x m n).eval scheme keys kg f c log k t
          (SubState.basis ((x, Vector.replicate _ 0), e)) =
        observe c (readPair x middle) (score n) := by
    simp only [basisReadAcrossSign, Program.eval.eq_3, gate, Program.eval_sign, eval_directRead,
      eval_measureAnswer _ _ _ _ hf, readPair, observe_bind, observe_pure, score, middle]
  rw [fold, fold]
  unfold observe
  apply tsum_congr
  rintro ⟨r, d⟩
  by_cases h : (r, d) ∈ support ((simulateQ (RandomOracleModel.impl _ _) (readPair x middle)).run c)
  · simp only [score, readPair_agrees x middle c r d h]
  · rw [prEvent_eq_zero_of_forall_mem_support _ (· = (r, d)) fun z hz he => h (he ▸ hz),
      zero_mul, zero_mul]

end SLHDSA.SHAKE128s.QuantumGame

namespace SLHDSA.SHAKE128s.CanonicalOverlay
open QuantumGame ForsCoverage ShareGame

/-- After signing and any intervening compressed program, signing at the same
frame returns the original digest and signature on the entire surviving branch. -/
theorem repeatSigningAfterProgram {D : Finset Bytes} {A W : QReg} {α : Type}
    (setup : Setup) (memo : Bytes → Digest) (request : Message) {f : Bytes}
    (hf : request.frame = some f) (inside : Hashing.messageInput (memo f) setup.pk f ∈ D)
    (word : HashOutput) (ρ : Matrix (A × Database D DigestBits) (A × Database D DigestBits) ℂ)
    (total : CompressedTotalTable ρ) (p : QComp (qromSpec D DigestBits) A W α) (b : α)
    (z : SigningResult) :
    let R := compressedRuntime D DigestBits
    let draw := some (memo f, word)
    let result : SigningResult := (draw, assembleSignature setup draw)
    let signed := (R.run₂ .instruments (coverageSign D A setup memo request)).branch result ρ
    let arrived := (R.run₂ .instruments p).branch b signed
    (R.run₂ .instruments (coverageSign D W setup memo request)).branch z arrived =
      (SubInstrument.pure result).branch z arrived := by
  dsimp only
  apply run₂_coverageSign_recorded setup memo request hf inside word
  rw [QuantumRuntime.branch_run₂ _ _ p b]
  exact (record_coverageSign setup memo request hf inside word total).run .instruments p ⟨W, rfl, b⟩

open scoped Kronecker in
/-- A signer on a half-trace mixed spectator keeps exactly half a unit of total
answer mass while reading from the empty compressed database. -/
theorem freshSigning_halfTrace :
    let ρ := ((4 : ℂ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ⊗ₖ
      (SubState.basis (Database.empty : Database Bool (ZMod 2))).matrix
    AdaptiveFors.freshReadWeight (W := QReg.of (Fin 2)) (fun b : Bool => b)
      (fun _ _ _ => 1) ρ = 1 / 2 := by
  intro ρ
  rw [AdaptiveFors.freshReadWeight_one]
  norm_num [ρ, Matrix.trace_kronecker, Matrix.trace_smul]

end SLHDSA.SHAKE128s.CanonicalOverlay
