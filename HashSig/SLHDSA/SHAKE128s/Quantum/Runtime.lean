/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.WeightedRun
public import HashSig.SLHDSA.SHAKE128s.Quantum.XorGate
public import VCVio.Quantum.Oracle.ClassicalPhase

/-!
# Shared SHAKE calls on the finite analysis domain

A coherent call on the byte window and a classical phase on the analysis domain use the
same additive oracle port. The state laws retain the adversary's whole workspace.
-/

public section

open Quantum OracleComp OracleSpec Matrix
open scoped ENNReal

namespace SLHDSA.SHAKE128s.QuantumGame

attribute [local instance] answerXorGroup

/-- The inclusion of an entire coherent window into the finite set used to sample SHAKE. -/
def Address.intoDomain {B : ℕ} (D : Finset Bytes) (covers : ∀ x : Address B, x.bytes ∈ D) :
    Address B ↪ D :=
  ⟨fun x => ⟨x.bytes, covers x⟩, fun _ _ h => Address.bytes_injective (congrArg Subtype.val h)⟩

/-- One coherent byte-window query on the domain port, with arbitrary spectator memory. -/
noncomputable def windowCall {B : ℕ} (D : Finset Bytes) (covers : ∀ x : Address B, x.bytes ∈ D)
    (E : QReg) :
    QComp (qromSpec D FIPS205.Answer) (QReg.of (Workspace B E)) (QReg.of (Workspace B E)) Unit :=
  QuantumComp.embedCalls (AdditiveOracle.addressEmbedding (Address.intoDomain D covers) _)
    (QuantumComp₂.query (spec := qromSpec (Address B) FIPS205.Answer) () E (Equiv.refl _))

/-- The syntax of a coherent window call spends one point on the shared port. -/
theorem windowCall_budget {B : ℕ} (D : Finset Bytes) (covers : ∀ x : Address B, x.bytes ∈ D)
    (E : QReg) : (windowCall D covers E).IsQueryBound fun _ => 1 := by
  apply AdditiveOracle.isQueryBound_embed
  exact (QuantumComp₂.isQueryBound_query_iff _ _ _ _).mpr Nat.one_pos

/-- For each fixed finite table the branch instrument is exactly the game's byte-XOR gate,
framed by the spectator memory and the standard runtime's trivial private register. -/
theorem run_windowCall {B : ℕ} (D : Finset Bytes) (covers : ∀ x : Address B, x.bytes ∈ D)
    (table : D → FIPS205.Answer) (E : QReg) :
    (additiveOracleRuntime table).run₂ .instruments (windowCall D covers E) =
      ((SubInstrument.relabel (queryPerm (table ∘ Address.intoDomain D covers))).frame E).frame
        Unit := by
  unfold windowCall
  rw [AdditiveOracle.run₂_embed, AdditiveOracle.run₂_query]
  rw [oracleEquiv_eq_queryPerm]

namespace Runtime

variable {B : ℕ} {E : QReg} {D : Finset Bytes}

private abbrev Wire (D : Finset Bytes) (B : ℕ) (E : QReg) :=
  QComp (qromSpec D FIPS205.Answer) (QReg.of (Workspace B E)) (QReg.of (Workspace B E))

/-- Route a raw phase address to the finite table. On the analysis domain the returned
address has exactly the original bytes. -/
def address (D : Finset Bytes) (covers : ∀ x : Address B, x.bytes ∈ D) (s : Bytes) : D :=
  if h : s ∈ D then ⟨s, h⟩ else Address.intoDomain D covers ⟨0, Fin.elim0⟩

@[simp] theorem address_of_mem (covers : ∀ x : Address B, x.bytes ∈ D) (s : D) :
    address D covers s.val = s := by simp [address]

/-- Routing a phase supported in the domain gives exactly the fixed-table computation
obtained by restricting its query tree, including its private coins. -/
theorem simulate_address {α : Type} (covers : ∀ x : Address B, x.bytes ∈ D)
    (table : D → FIPS205.Answer) (p : OracleComp (Game.World FIPS205.Answer) α)
    (hp : AllQueriesSatisfy p (Sum.elim (fun _ => True) (· ∈ D))) :
    simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn (table ∘ address D covers))) p =
      simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table))
        (restrictRandomOracleQueries D p hp) := by
  induction p using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    cases t with
    | inl n =>
      rw [restrictRandomOracleQueries_uniformQuery_bind]
      simp only [simulateQ_bind, simulateQ_spec_query]
      exact congrArg _ (funext fun y => ih y _)
    | inr x =>
      rw [restrictRandomOracleQueries_hashQuery_bind]
      simp only [simulateQ_bind, simulateQ_spec_query]
      have hx : x ∈ D := ((allQueriesSatisfy_query_bind_iff ..).mp hp).1
      change (pure (table (address D covers x)) >>= _) = (pure (table ⟨x, hx⟩) >>= _)
      rw [show address D covers x = ⟨x, hx⟩ from address_of_mem covers ⟨x, hx⟩, pure_bind,
        pure_bind]
      apply ih

/-- On a supported classical phase the compiled branch acts on the entire register by
the output probability of the domain-restricted raw computation. -/
theorem branch_phase_restricted {α : Type} (covers : ∀ x : Address B, x.bytes ∈ D) (W : QReg)
    (table : D → FIPS205.Answer) (p : OracleComp (Game.World FIPS205.Answer) α)
    (hp : AllQueriesSatisfy p (Sum.elim (fun _ => True) (· ∈ D))) (a : α) :
    ((additiveOracleRuntime table).run₂ .instruments
        (AdditiveOracle.phase (address D covers) W p)).branch a =
      ((Pr{let z ← (simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table))
        (restrictRandomOracleQueries D p hp))}[z = a]).toReal : ℂ) • LinearMap.id := by
  rw [AdditiveOracle.branch_phase, simulate_address covers table p hp]

private abbrev Phase (D : Finset Bytes) (B : ℕ) (E : QReg) :=
  {α : Type} → OracleComp (Game.World FIPS205.Answer) α → Wire D B E α

private noncomputable def programWith {PK SK : Type}
    (scheme : Game.ExternalScheme FIPS205.Answer PK SK)
    (phase : Phase D B E) (gate : Wire D B E Unit) (keys : SK × PK) (kg : ℕ) :
    Program B E → Game.SigningLog → Game.Counts → ℕ → Wire D B E Result
  | .finish g, signed, counts, total => do
    let z ← phase (Game.countAllHashes (Game.countQueries
      (fun i => Game.Counts.single .verification (Game.hashCost i))
      (scheme.verify keys.2 g.message g.signature)))
    let out : Game.Outcome := ⟨g, signed, z.1.1, counts + z.1.2⟩
    return (out, Game.sourceCounts out kg (total + z.2))
  | .block calls _ next, signed, counts, total => do
    let z ← phase (Game.countAllHashes (Game.runPhase scheme keys.1 calls signed))
    programWith scheme phase gate keys kg (next z.1.1.1) z.1.2 (counts + z.1.1.2) (total + z.2)
  | .hash next, signed, counts, total => do
    let _ ← gate
    programWith scheme phase gate keys kg next signed (counts + Game.Counts.single .hash 1)
      (total + 1)
  | .act op next, signed, counts, total => do
    let i ← QComp.act op
    programWith scheme phase gate keys kg (next i) signed counts total

private noncomputable def experimentWith {PK SK : Type}
    (scheme : Game.ExternalScheme FIPS205.Answer PK SK) (adv : Adversary B E PK)
    (phase : Phase D B E) (gate : Wire D B E Unit) : Wire D B E Result := do
  let z ← phase (Game.countAllHashes scheme.keygen)
  programWith scheme phase gate z.1 z.2 (adv.main z.1.2) [] 0 0

private theorem run_programWith_congr {PK SK : Type}
    (scheme : Game.ExternalScheme FIPS205.Answer PK SK) (table : D → FIPS205.Answer)
    (phase₁ phase₂ : Phase D B E) (gate₁ gate₂ : Wire D B E Unit)
    (hp : ∀ {α : Type} (p : OracleComp (Game.World FIPS205.Answer) α),
      (additiveOracleRuntime table).run₂ .instruments (phase₁ p) =
        (additiveOracleRuntime table).run₂ .instruments (phase₂ p))
    (hg : (additiveOracleRuntime table).run₂ .instruments gate₁ =
      (additiveOracleRuntime table).run₂ .instruments gate₂)
    (keys : SK × PK) (kg : ℕ) (p : Program B E) (signed : Game.SigningLog)
    (counts : Game.Counts) (total : ℕ) :
    (additiveOracleRuntime table).run₂ .instruments
        (programWith scheme phase₁ gate₁ keys kg p signed counts total) =
      (additiveOracleRuntime table).run₂ .instruments
        (programWith scheme phase₂ gate₂ keys kg p signed counts total) := by
  induction p generalizing signed counts total with
  | finish g => simp only [programWith, bind, QuantumRuntime.run₂_bind, hp]
  | block calls fits next ih =>
    simp only [programWith, bind, QuantumRuntime.run₂_bind, hp, ih]
  | hash next ih => simp only [programWith, bind, QuantumRuntime.run₂_bind, hg, ih]
  | act op next ih => simp only [programWith, bind, QuantumRuntime.run₂_bind, ih]

variable {PK SK : Type} (scheme : Game.ExternalScheme FIPS205.Answer PK SK)
  (adv : Adversary B E PK)

/-- Compile key generation, the adaptive adversary with classical signing, and the final
verification to one additive SHAKE port. The input is the adversary's initial workspace. -/
noncomputable def compile : QComp (qromSpec (analysisDomain scheme adv) FIPS205.Answer)
    (QReg.of (Workspace B E)) (QReg.of (Workspace B E)) Result :=
  experimentWith scheme adv
    (fun p => AdditiveOracle.phase (address _ (Address.mem_analysisDomain scheme adv)) _ p)
    (windowCall _ (Address.mem_analysisDomain scheme adv) E)

/-- Evaluate the same adaptive game with local coins, classical lookups into a fixed table
and the byte-XOR permutation of its window. All branches return the wire result. -/
noncomputable def fixed (table : analysisDomain scheme adv → FIPS205.Answer) :
    QComp (qromSpec (analysisDomain scheme adv) FIPS205.Answer)
      (QReg.of (Workspace B E)) (QReg.of (Workspace B E)) Result :=
  let covers := Address.mem_analysisDomain scheme adv
  experimentWith scheme adv
    (fun p => (simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn (table ∘ address _ covers))) p
      ).toQuantumAt (QComp.coinImpl _ _))
    (QComp.act ((SubInstrument.relabel (queryPerm (table ∘ Address.intoDomain _ covers))).frame E))

/-- For every fixed table the compiled port program and the local fixed-table evaluator have
equal instruments on the complete result, for every input matrix including substates. -/
theorem run_compile (table : analysisDomain scheme adv → FIPS205.Answer) :
    (additiveOracleRuntime table).run₂ .instruments (compile scheme adv) =
      (additiveOracleRuntime table).run₂ .instruments (fixed scheme adv table) := by
  unfold compile fixed experimentWith
  simp only [bind, QuantumRuntime.run₂_bind]
  rw [AdditiveOracle.run_phase]
  apply congrArg
  funext z
  apply run_programWith_congr
  · intro α p
    exact AdditiveOracle.run_phase _ _ _ _
  · rw [run_windowCall, QuantumRuntime.run₂_act, SubInstrument.bind_pure]
    rfl

end Runtime

end SLHDSA.SHAKE128s.QuantumGame
