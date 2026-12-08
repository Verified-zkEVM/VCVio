/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import HashSig.SLHDSA.SHAKE128s.Quantum.Game
public import VCVio.OracleComp.QueryTracking.RandomOracle.FiniteSupport
import all HashSig.SLHDSA.SHAKE128s.Quantum.Game

/-!
# Finite raw address support of the quantum signature game

A finite analysis domain contains the entire direct coherent window and the raw input
keys reached by key generation, classical blocks and verification. Classical continuations
are collected over the support of the expanded counted phase.
-/

public section

open OracleComp OracleSpec Quantum
open scoped ENNReal

namespace SLHDSA.SHAKE128s.QuantumGame

local instance (i : (Game.World FIPS205.Answer).Domain) :
    Finite ((Game.World FIPS205.Answer).Range i) :=
  match i with
  | .inl n => inferInstanceAs (Finite (Fin (n + 1)))
  | .inr _ => inferInstanceAs (Finite FIPS205.Answer)

variable {α : Type}

/-- Raw keys of a classical phase and its continuations on all supported outcomes. -/
noncomputable def phaseKeys (p : OracleComp (Game.World FIPS205.Answer) α)
    (next : α → Finset Bytes) : Finset Bytes := by
  classical
  exact possibleRandomOracleKeys p ∪ (support_finite p).toFinset.biUnion next

/-- Every raw key in the phase belongs to the collected keys. -/
theorem phaseKeys_allQueriesSatisfy (p : OracleComp (Game.World FIPS205.Answer) α)
    (next : α → Finset Bytes) :
    AllQueriesSatisfy p (Sum.elim (fun _ => True) (· ∈ phaseKeys p next)) := by
  classical
  exact (allQueriesSatisfy_possibleRandomOracleKeys p).mono fun i hi => by
    cases i with
    | inl _ => trivial
    | inr t => exact Finset.mem_union_left _ hi

/-- The collected keys include the continuation for each possible phase outcome. -/
theorem subset_phaseKeys_of_mem_support (p : OracleComp (Game.World FIPS205.Answer) α)
    (next : α → Finset Bytes) {z : α} (hz : z ∈ support p) :
    next z ⊆ phaseKeys p next := by
  classical
  intro s hs
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨z, by simpa using hz, hs⟩)

/-- Collect the raw addresses needed by a program from its current keys and signing log. -/
noncomputable def Program.rawKeys {B : ℕ} {E PK SK : Type} [Fintype E]
    (scheme : Game.ExternalScheme FIPS205.Answer PK SK) (keys : SK × PK) :
    Program B E → Game.SigningLog → Finset Bytes
  | .finish g, _ => phaseKeys (Game.countAllHashes (Game.countQueries
      (fun i => Game.Counts.single .verification (Game.hashCost i))
      (scheme.verify keys.2 g.message g.signature))) (fun _ => ∅)
  | .block calls _ next, signed =>
      phaseKeys (Game.countAllHashes (Game.runPhase scheme keys.1 calls signed))
        (fun z => rawKeys scheme keys (next z.1.1.1) z.1.2)
  | .hash next, signed => phaseKeys (readWindow B) (fun _ => rawKeys scheme keys next signed)
  | .act _ next, signed => by
      classical
      exact Finset.univ.biUnion fun i => rawKeys scheme keys (next i) signed

/-- Collect the raw keys for the entire experiment before choosing the oracle.
The initial coherent address register embeds even for a program with no coherent calls. -/
noncomputable def analysisDomain {B : ℕ} {E PK SK : Type} [Fintype E]
    (scheme : Game.ExternalScheme FIPS205.Answer PK SK) (a : Adversary B E PK) :
    Finset Bytes := by
  classical
  exact Finset.univ.image (Address.bytes (B := B)) ∪
    phaseKeys (Game.countAllHashes scheme.keygen)
      (fun z => (a.main z.1.2).rawKeys scheme z.1 [])

/-- Every direct-window address embeds with its original bytes. -/
theorem Address.mem_analysisDomain {B : ℕ} {E PK SK : Type} [Fintype E]
    (scheme : Game.ExternalScheme FIPS205.Answer PK SK) (a : Adversary B E PK)
    (x : Address B) : x.bytes ∈ analysisDomain scheme a := by
  classical
  exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))

/-- Localize an arbitrary phase observation to a finite raw domain.
The result and the reembedded final cache agree before projecting to a chosen statistic. -/
theorem observe_eq_restrict (p : OracleComp (Game.World FIPS205.Answer) α)
    (D : Finset Bytes) (h : AllQueriesSatisfy p (Sum.elim (fun _ => True) (· ∈ D)))
    (c : Cache) (f : α → Cache → ℝ≥0∞) :
    observe c p f =
      ∑' z, Pr{let y ← (randomOracleLoggedRun (restrictRandomOracleQueries D p h)
          (restrictCache D c))}[y = z] * f z.1.1 (extendCache D c z.2) := by
  classical
  unfold observe
  let impl := (ofFn (fun _ : Bytes => FIPS205.Answer)).romImpl
  change (∑' z, Pr{let y ← (simulateQ impl p).run c}[y = z] * f z.1 z.2) = _
  rw [← randomOracleLoggedRun_project, tsum_prEvent_map_mul, ←
    randomOracleLoggedRun_restrictCache D p h c, tsum_prEvent_map_mul]
  rfl

private theorem phase_supported (p : OracleComp (Game.World FIPS205.Answer) α)
    (c : Cache) {f g : α → Cache → ℝ≥0∞} (h : ∀ a ∈ support p, ∀ d, f a d = g a d) :
    observe c p f = observe c p g := by
  unfold observe
  apply tsum_congr
  intro z
  by_cases hz : z ∈ support ((simulateQ (RandomOracleModel.impl Bytes FIPS205.Answer) p).run c)
  · rw [h z.1 (mem_support_of_mem_support_simulateQ_run _ _ _ hz)]
  · rw [prEvent_eq_zero_of_not_mem_support _ hz, zero_mul, zero_mul]

private theorem phaseKeys_in_domain (p : OracleComp (Game.World FIPS205.Answer) α)
    (next : α → Finset Bytes) {D : Finset Bytes} (hs : phaseKeys p next ⊆ D) :
    AllQueriesSatisfy p (Sum.elim (fun _ => True) (· ∈ D)) :=
  (phaseKeys_allQueriesSatisfy p next).mono fun i hi => by
    cases i with
    | inl _ => trivial
    | inr _ => exact hs hi

/-- A finite-domain phase observer whose continuation only needs to be defined on the
possible returned values. This matches the original observer with the cache reembedded. -/
noncomputable def observeRestricted (D : Finset Bytes)
    (p : OracleComp (Game.World FIPS205.Answer) α)
    (h : AllQueriesSatisfy p (Sum.elim (fun _ => True) (· ∈ D))) (c : Cache)
    (f : (a : α) → a ∈ support p → Cache → ℝ≥0∞) : ℝ≥0∞ := by
  classical
  exact ∑' z, Pr{let y ← (randomOracleLoggedRun (restrictRandomOracleQueries D p h)
      (restrictCache D c))}[y = z] *
    if hz : z.1.1 ∈ support p then f z.1.1 hz (extendCache D c z.2) else 0

/-- The finite-domain phase observer matches any original continuation agreeing on the
supported values. Both observations retain the weight of the actual substate. -/
theorem observeRestricted_eq_observe (D : Finset Bytes)
    (p : OracleComp (Game.World FIPS205.Answer) α)
    (h : AllQueriesSatisfy p (Sum.elim (fun _ => True) (· ∈ D))) (c : Cache)
    (f : (a : α) → a ∈ support p → Cache → ℝ≥0∞) (g : α → Cache → ℝ≥0∞)
    (hf : ∀ a (ha : a ∈ support p) d, f a ha d = g a d) :
    observeRestricted D p h c f = observe c p g := by
  classical
  unfold observeRestricted
  rw [← observe_eq_restrict p D h c (fun a d => if ha : a ∈ support p then f a ha d else 0)]
  exact phase_supported p c fun a ha d => (dite_eq_left ha).trans (hf a ha d)

/-- Run each classical phase on the same finite domain and reembed its cache for the next phase.
The coherent gate and the local instrument use their original quantum substate. -/
noncomputable def Program.evalRestricted {B : ℕ} {E PK SK : Type}
    [Fintype E] [DecidableEq E] (D : Finset Bytes)
    (scheme : Game.ExternalScheme FIPS205.Answer PK SK) (keys : SK × PK) (keygen : ℕ)
    (event : Result → ℝ≥0∞) :
    (p : Program B E) → Cache → (signed : Game.SigningLog) → p.rawKeys scheme keys signed ⊆ D →
      Game.Counts → ℕ → SubState (Workspace B E) → ℝ≥0∞
  | .finish g, c, signed, h, counts, total, ρ =>
    let phase := Game.countAllHashes (Game.countQueries
      (fun i => Game.Counts.single .verification (Game.hashCost i))
      (scheme.verify keys.2 g.message g.signature))
    observeRestricted D phase (phaseKeys_in_domain phase _ h) c fun z _ _ =>
      let out : Game.Outcome := ⟨g, signed, z.1.1, counts + z.1.2⟩
      ENNReal.ofReal ρ.matrix.trace.re * event (out, Game.sourceCounts out keygen (total + z.2))
  | .block calls _ next, c, signed, h, counts, total, ρ =>
    let phase := Game.countAllHashes (Game.runPhase scheme keys.1 calls signed)
    observeRestricted D phase (phaseKeys_in_domain phase _ h) c fun z hz d =>
      evalRestricted D scheme keys keygen event (next z.1.1.1) d z.1.2
        ((subset_phaseKeys_of_mem_support phase _ hz).trans h) (counts + z.1.1.2) (total + z.2) ρ
  | .hash next, c, signed, h, counts, total, ρ =>
    observeRestricted D (readWindow B) (phaseKeys_in_domain (readWindow B) _ h) c fun H hH d =>
      evalRestricted D scheme keys keygen event next d signed
        ((subset_phaseKeys_of_mem_support (readWindow B) _ hH).trans h)
        (counts + Game.Counts.single .hash 1) (total + 1)
        (((SubInstrument.relabel (queryPerm H)).frame E).post ρ ())
  | .act op next, c, signed, h, counts, total, ρ =>
    ∑ i, evalRestricted D scheme keys keygen event (next i) c signed
      ((Finset.subset_biUnion_of_mem (u := fun j => rawKeys scheme keys (next j) signed)
        (Finset.mem_univ i)).trans h) counts total (op.post ρ i)

/-- Restricting the raw keys preserves any observation of the program, including its five
source counts and ordered signing log, from an arbitrary input substate. -/
theorem Program.evalRestricted_eq_eval {B : ℕ} {E PK SK : Type} [Fintype E] [DecidableEq E]
    (scheme : Game.ExternalScheme FIPS205.Answer PK SK) (keys : SK × PK) (kg : ℕ)
    (event : Result → ℝ≥0∞) (D : Finset Bytes) (p : Program B E)
    (c : Cache) (signed : Game.SigningLog) (h : p.rawKeys scheme keys signed ⊆ D)
    (counts : Game.Counts) (total : ℕ) (ρ : SubState (Workspace B E)) :
    p.evalRestricted D scheme keys kg event c signed h counts total ρ =
      p.eval scheme keys kg event c signed counts total ρ := by
  induction p generalizing c signed counts total ρ with
  | finish g =>
      rw [Program.evalRestricted, Program.eval]
      exact observeRestricted_eq_observe _ _ _ _ _ _ fun _ _ _ => rfl
  | block calls fits next ih =>
      rw [Program.evalRestricted, Program.eval]
      exact observeRestricted_eq_observe _ _ _ _ _ _ fun z _ d => ih z.1.1.1 d _ _ _ _ _
  | hash next ih =>
      rw [Program.evalRestricted, Program.eval]
      exact observeRestricted_eq_observe _ _ _ _ _ _ fun _ _ d => ih d _ _ _ _ _
  | act op next ih =>
      rw [Program.evalRestricted, Program.eval]
      exact Finset.sum_congr rfl fun i _ => ih i _ _ _ _ _ _

/-- Run the experiment on any finite domain containing its required keys. The same cache
passes from key generation to the rest of the game, including honest reads outside the
direct coherent window. -/
noncomputable def experimentRestricted {B : ℕ} {E PK SK : Type} [Fintype E] [DecidableEq E]
    (scheme : Game.ExternalScheme FIPS205.Answer PK SK) (a : Adversary B E PK)
    (D : Finset Bytes) (hD : analysisDomain scheme a ⊆ D) (event : Result → ℝ≥0∞) : ℝ≥0∞ := by
  classical
  let next := fun z : (SK × PK) × ℕ => (a.main z.1.2).rawKeys scheme z.1 []
  have hphase : phaseKeys (Game.countAllHashes scheme.keygen) next ⊆ D :=
    Finset.subset_union_right.trans hD
  exact observeRestricted D (Game.countAllHashes scheme.keygen)
    (phaseKeys_in_domain _ next hphase) ∅ fun z hz c =>
      (a.main z.1.2).evalRestricted D scheme z.1 z.2 event c []
        ((subset_phaseKeys_of_mem_support _ next hz).trans hphase) 0 0 a.initial

/-- The complete wire experiment agrees with its finite-domain evaluator for every postprocessing
function on the public outcome and source counts. -/
theorem experimentRestricted_eq_experiment {B : ℕ} {E PK SK : Type} [Fintype E] [DecidableEq E]
    (scheme : Game.ExternalScheme FIPS205.Answer PK SK) (a : Adversary B E PK)
    (D : Finset Bytes) (hD : analysisDomain scheme a ⊆ D) (event : Result → ℝ≥0∞) :
    experimentRestricted scheme a D hD event = experiment scheme a event := by
  rw [experimentRestricted, experiment]
  exact observeRestricted_eq_observe _ _ _ _ _ _ fun _ _ _ => Program.evalRestricted_eq_eval ..

end SLHDSA.SHAKE128s.QuantumGame
