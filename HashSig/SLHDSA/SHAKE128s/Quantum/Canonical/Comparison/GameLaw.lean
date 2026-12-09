/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.Experiment
public import HashSig.SLHDSA.SHAKE128s.Quantum.WeightedRun
import all HashSig.SLHDSA.SHAKE128s.Quantum.WeightedRun

/-!
# The weighted wire experiment under canonical sampling

The weighted outcome retains the forgery, signing log, stock verification decision and branch
weight. It suffices for the strong-forgery event even when local instruments can lose trace.
-/

public section

open OracleComp OracleSpec Quantum MeasureTheory
open scoped ENNReal

namespace SLHDSA.SHAKE128s.CanonicalOverlay

open QuantumGame
open SLHDSA.SHAKE128s.CanonicalGraph (Cells Padding)

local notation "extendHashTable" => OracleComp.extendTable (R := fun _ : Bytes => HashOutput)

/-- Project the weighted trace to the game outcome, keeping the weight of empty branches. -/
def weightedOutcome (z : WeightedResult) : Option Game.Outcome × ℝ≥0∞ :=
  (z.1.map Prod.fst, z.2)

private theorem erase_keygen_count {B : ℕ} {E PK SK : Type} [Fintype E] [DecidableEq E]
    (scheme : Game.ExternalScheme FIPS205.Answer PK SK) (keys : SK × PK) (kg : ℕ)
    (p : Program B E) (log : Game.SigningLog) (counts : Game.Counts) (total : ℕ)
    (ρ : SubState (Workspace B E)) :
    weightedOutcome <$> p.weightedRun scheme keys kg log counts total ρ =
      weightedOutcome <$> p.weightedRun scheme keys 0 log counts total ρ := by
  induction p generalizing log counts total ρ with
  | finish g =>
    simp only [Program.weightedRun, map_bind, map_pure, weightedOutcome, Option.map_some]
  | block calls fits next ih => simp only [Program.weightedRun, map_bind, ih]
  | hash next ih => simp only [Program.weightedRun, map_bind, ih]
  | @act n op next ih =>
    cases n with
    | zero => rfl
    | succ n =>
      simp only [Program.weightedRun, map_bind, Functor.map_map]
      apply bind_congr
      intro i
      let scale := fun z : Option Game.Outcome × ℝ≥0∞ => (z.1, (n + 1 : ℕ) * z.2)
      have h := congrArg (Functor.map scale) (ih i log counts total (op.post ρ i))
      simpa only [Functor.map_map, weightedOutcome, WeightedResult.scale, scale, Nat.cast_add,
        Nat.cast_one] using h

private theorem weightedOutcome_experiment {B : ℕ} {E PK SK : Type} [Fintype E] [DecidableEq E]
    (scheme : Game.ExternalScheme FIPS205.Answer PK SK) (a : Adversary B E PK) :
    weightedOutcome <$> weightedExperiment scheme a =
      scheme.keygen >>= fun keys => weightedOutcome <$>
        (a.main keys.2).weightedRun scheme keys 0 [] 0 0 a.initial := by
  rw [weightedExperiment, map_bind]
  simp_rw [erase_keygen_count]
  conv_rhs => rw [← Game.fst_map_countAllHashes scheme.keygen, bind_map_left]

private theorem simulate_restricted {α : Type} (D : Finset Bytes) (H : Bytes → HashOutput)
    (p : OracleComp (Game.World FIPS205.Answer) α)
    (hp : AllQueriesSatisfy p (Sum.elim (fun _ => True) (· ∈ D))) :
    simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn (fun x : D => Bridge.answerEquiv (H x))))
        (restrictRandomOracleQueries D p hp) = simulateQ (wireReads H) p := by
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
      change (pure (Bridge.answerEquiv (H x)) >>= _) = (pure (Bridge.answerEquiv (H x)) >>= _)
      simp only [pure_bind]
      apply ih

/-- Run the original wire adversary and final verifier at a fixed full table and key pair.
The public key selects the adversary's program; the secret key is available to the signer. -/
noncomputable def weightedAfterKeys {B : ℕ} {E : Type} [Fintype E] [DecidableEq E]
    (a : Adversary B E (PublicKeyCore FIPS205.core)) (H : Bytes → HashOutput)
    (keys : SecretKeyCore FIPS205.core × PublicKeyCore FIPS205.core) :
    ProbComp (Option Game.Outcome × ℝ≥0∞) :=
  simulateQ (wireReads H) (weightedOutcome <$>
    (a.main keys.2).weightedRun FIPS205.scheme keys 0 [] 0 0 a.initial)

/-- Canonical sampling followed by the stock signing adversary and final verification,
all on the resulting full table. The sampler includes every setup. -/
noncomputable def canonicalWeightedRun {B : ℕ} {E : Type} [Fintype E] [DecidableEq E]
    (a : Adversary B E (PublicKeyCore FIPS205.core)) (D : Finset Bytes) :
    ProbComp (Option Game.Outcome × ℝ≥0∞) := do
  let seeds ← $ᵗ (Digest × Digest)
  let p ← $ᵗ ((D → HashOutput) × (Cells × Padding))
  let setup : Setup := ⟨seeds.1, seeds.2, p.2⟩
  weightedAfterKeys a (full setup (extendHashTable D p.1)) (canonicalKeys setup)

/-- The canonical sampler preserves the complete weighted outcome of the wire experiment
on every finite domain containing the canonical addresses and the adversary's analysis domain. -/
theorem canonicalWeightedRun_eq_wire {B : ℕ} {E : Type} [Fintype E] [DecidableEq E]
    (a : Adversary B E (PublicKeyCore FIPS205.core)) (D : Finset Bytes)
    (hc : canonicalDomain ⊆ D) (ha : analysisDomain FIPS205.scheme a ⊆ D) :
    canonicalWeightedRun a D =ᵈ
      weightedOutcome <$> (do
        let table ← $ᵗ (D → FIPS205.Answer)
        weightedExperimentAt FIPS205.scheme a D ha table : ProbComp _) := by
  let next := fun p : (D → HashOutput) ×
      (SecretKeyCore FIPS205.core × PublicKeyCore FIPS205.core) =>
    weightedAfterKeys a (extendHashTable D p.1) p.2
  have law := (canonicalTable_keygen_eq_stock D hc).bind_left next
  simp only [bind_assoc, pure_bind, next] at law
  have extend (setup : Setup) (base : D → HashOutput) :=
    extendTable_full D setup base (fun node => hc (canonicalInput_mem_canonicalDomain _ _ node))
  simp only [extend] at law
  refine law.trans ?_
  let e := Equiv.piCongrRight (fun _ : D => Bridge.answerEquiv)
  have uniform := SampleableType.map_uniformSample_evalDistEq_of_bijective e.bijective
  rw [map_bind]
  refine EvalDistEq.trans ?_ (uniform.bind_left (fun table =>
    weightedOutcome <$> weightedExperimentAt FIPS205.scheme a D ha table))
  rw [bind_map_left]
  refine EvalDistEq.bind_right _ fun table => ?_
  have sim := simulate_restricted D (extendHashTable D table) (weightedExperiment FIPS205.scheme a)
    (weightedExperiment_allQueriesSatisfy _ _ _ ha)
  simp only [extendTable_subtype] at sim
  unfold weightedExperimentAt
  rw [show e table = fun x : D => Bridge.answerEquiv (table x) from rfl, sim,
    ← simulateQ_map, weightedOutcome_experiment, simulateQ_bind]
  rfl

/-- The wire strong-forgery advantage is the expected winning weight in the canonical
experiment, for every finite direct-query window. An empty branch contributes zero. -/
theorem advantage_eq_canonical {B : ℕ} {E : Type} [Fintype E] [DecidableEq E]
    (a : Adversary B E (PublicKeyCore FIPS205.core)) (D : Finset Bytes)
    (hc : canonicalDomain ⊆ D) (ha : analysisDomain FIPS205.scheme a ⊆ D) :
    letI : MeasurableSpace (Option Game.Outcome × ℝ≥0∞) := ⊤
    advantage a = ∫⁻ z, z.2 * z.1.elim 0 (fun out => if Game.Wins out then 1 else 0)
      ∂𝒟[canonicalWeightedRun a D] := by
  classical
  let : MeasurableSpace WeightedResult := ⊤
  let : MeasurableSpace (Option Game.Outcome × ℝ≥0∞) := ⊤
  rw [advantage, experiment_eq_lintegral_fixed_table _ _ _ D ha,
    (canonicalWeightedRun_eq_wire a D hc ha).evalDist_eq]
  rw [lintegral_evalDist_eq_tsum, lintegral_evalDist_eq_tsum, tsum_prEvent_map_mul]
  apply tsum_congr
  rintro ⟨opt, w⟩
  cases opt <;> rfl

end SLHDSA.SHAKE128s.CanonicalOverlay
