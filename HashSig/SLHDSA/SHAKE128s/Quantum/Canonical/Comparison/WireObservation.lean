/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.GameLaw
public import HashSig.SLHDSA.SHAKE128s.Quantum.Runtime.Observer
import HashSig.SLHDSA.SHAKE128s.Bridge.Wire.Equality
import HashSig.SLHDSA.SHAKE128s.Quantum.Randomizer.Gate
import HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Tables.Signer
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Tables.Overlay
import all HashSig.SLHDSA.SHAKE128s.Quantum.Runtime.Observer
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.GameLaw
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.Terminal
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.Transport
import all HashSig.SLHDSA.SHAKE128s.Quantum.WeightedRun

/-!
# Observing a strong forgery on the full canonical table

The fixed-table wire instrument and the weighted wire trace give the same winning mass on
every input substate. Verification sees the complete forgery and the ordered signing log.
-/

public section

open Quantum OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace SLHDSA.SHAKE128s.CanonicalOverlay

open QuantumGame QuantumGame.Runtime

private noncomputable def accept (H : Bytes → HashOutput) (pk : PublicKey)
    (z : Game.Forgery × Game.SigningLog) : ℝ≥0∞ :=
  if HiddenVerifier.wireVerifyResult (QueryCache.ofFn (some ∘ H))
    pk z.1.message z.1.signature = true ∧ Game.Fresh z.2 z.1 then 1 else 0

private noncomputable def win (r : Result) : ℝ≥0∞ := if Game.Wins r.1 then 1 else 0

private theorem avg_fst {α β : Type} (p : ProbComp (α × β)) (f : α → ℝ≥0∞) :
    avg p (fun z => f z.1) = avg (Prod.fst <$> p) f :=
  (tsum_prEvent_map_mul p Prod.fst f).symm

private theorem avg_uncount {α : Type} (H : Bytes → HashOutput)
    (p : OracleComp (Game.World FIPS205.Answer) α) (f : α → ℝ≥0∞) :
    avg (simulateQ (wireReads H) (Game.countAllHashes p)) (fun z => f z.1) =
      avg (simulateQ (wireReads H) p) f := by
  rw [avg_fst, ← simulateQ_map, Game.fst_map_countAllHashes]

attribute [local irreducible] FIPS205.scheme

private theorem avg_verify (H : Bytes → HashOutput) (pk : PublicKey) (g : Game.Forgery)
    (f : Bool → ℝ≥0∞) :
    avg (simulateQ (wireReads H) (Game.countAllHashes (Game.countQueries
      (fun i => Game.Counts.single .verification (Game.hashCost i))
      (FIPS205.scheme.verify (Bridge.pkMap pk) g.message g.signature)))) (fun z => f z.1.1) =
      f (HiddenVerifier.wireVerifyResult (QueryCache.ofFn (some ∘ H))
        pk g.message g.signature) := by
  rw [avg_uncount H _ (fun z : Bool × Game.Counts => f z.1), avg_fst _ f,
    ← simulateQ_map, Bridge.fst_map_countQueries, wireVerify_fixed, avg, tsum_prEvent_pure_mul]

private theorem observe_fixedWire {B : ℕ} {E : QReg} (H : Bytes → HashOutput)
    (sign : Message → SigningResult) (sk : SecretKeyCore FIPS205.core) (pk : PublicKey)
    (p : Program B E) (log : Game.SigningLog) (counts : Game.Counts) (total : ℕ)
    (ρ : SubState (Workspace B E)) :
    let R := fullWireRuntime (B := B) H sign
    observeResult (R.run₂ .instruments (fixedWireAdversary FIPS205.scheme sk H p log))
      (ρ.prod R.init) (accept H pk) =
    avg (simulateQ (wireReads H)
      (p.weightedRun FIPS205.scheme (sk, Bridge.pkMap pk) 0 log counts total ρ))
        (WeightedResult.score win) := by
  dsimp only
  let R := fullWireRuntime (B := B) H sign
  induction p generalizing log counts total ρ with
  | finish g =>
    simp only [fixedWireAdversary, run_pure, observe_pure', Program.weightedRun, simulateQ_bind,
      simulateQ_pure, avg, tsum_prEvent_bind_mul, tsum_prEvent_pure_mul, WeightedResult.score,
      Option.elim_some, SubState.trace_re_prod]
    have h := avg_verify H pk g (fun v => ENNReal.ofReal ρ.matrix.trace.re *
      (if v = true ∧ Game.Fresh log g then 1 else 0))
    simpa only [avg, accept, win, Game.Wins, R, SubState.trace_basis, Complex.one_re, mul_one]
      using h.symm
  | block calls fits next ih =>
    simp only [fixedWireAdversary, run_bind, Program.weightedRun, simulateQ_bind,
      avg, tsum_prEvent_bind_mul]
    erw [observe_coin_bind (W := QReg.of (Workspace B E)) R]
    let f := fun z : (_ × Game.Counts) × Game.SigningLog => observeResult
      (R.run₂ .instruments (fixedWireAdversary FIPS205.scheme sk H (next z.1.1) z.2))
      (ρ.prod R.init) (accept H pk)
    refine (avg_uncount H (Game.runPhase FIPS205.scheme sk calls log) f).symm.trans ?_
    apply tsum_congr
    intro a
    exact congrArg (_ * ·) (ih a.1.1.1 a.1.2 (counts + a.1.1.2) (total + a.2) ρ)
  | hash next ih =>
    simp only [fixedWireAdversary, run_bind, QuantumRuntime.run₂_act, SubInstrument.bind_pure,
      observe_bind', tsum_fintype, Fintype.sum_unique, post_frame_prod, Program.weightedRun,
      simulateQ_bind, wireReads, readWindow_fixed, pure_bind]
    exact ih log _ _ _
  | @act n op next ih =>
    cases n with
    | zero =>
      simp only [fixedWireAdversary, run_bind, QuantumRuntime.run₂_act, SubInstrument.bind_pure,
        observe_bind', tsum_fintype, Finset.univ_eq_empty, Finset.sum_empty, Program.weightedRun,
        simulateQ_pure, avg, tsum_prEvent_pure_mul, WeightedResult.score, Option.elim_none,
        mul_zero]
    | succ n =>
      simp only [fixedWireAdversary, run_bind, QuantumRuntime.run₂_act, SubInstrument.bind_pure,
        observe_bind', tsum_fintype, post_frame_prod, Program.weightedRun, simulateQ_bind,
        simulateQ_map, avg, tsum_prEvent_bind_mul, tsum_prEvent_map_mul, WeightedResult.score_scale]
      have coin (i : Fin (n + 1)) :
          Pr{let x ← simulateQ (wireReads H) (phaseCoin n)}[x = i] =
            (n + 1 : ℝ≥0∞)⁻¹ := by
        rw [phaseCoin, simulateQ_spec_query]
        change Pr{let x ← (liftM (unifSpec.query n) : ProbComp _)}[x = i] = _
        simpa [Finset.filter_eq', ENNReal.div_eq_inv_mul] using
          (prEvent_liftM_query_eq_card_div (spec := unifSpec) n (fun j => j = i))
      simp only [coin]
      apply Finset.sum_congr rfl
      intro i _
      rw [ih i log counts total]
      unfold avg
      simp_rw [← mul_assoc, mul_comm _ (n + 1 : ℝ≥0∞), mul_assoc, ENNReal.tsum_mul_left]
      rw [← mul_assoc, ENNReal.inv_mul_cancel (by positivity) (by simp), one_mul]

/-- Deterministic signing randomizers read from the PRF slice of the full overlay. -/
noncomputable def stockMemo (setup : Setup) (base : Bytes → HashOutput)
    (frame : Bytes) : Digest :=
  Hashing.truncate (full setup base (Hashing.randomizerInput setup.prf setup.publicSeed frame))

/-- The deterministic randomizer memo read from the base table at fixed seeds. -/
def baseMemo (prf publicSeed : Digest) (base : Bytes → HashOutput) (frame : Bytes) : Digest :=
  Hashing.truncate (base (Hashing.randomizerInput prf publicSeed frame))

/-- With distinct PRF and public seeds, all randomizer inputs retain their full base answers.
Canonical graph programming is confined to inputs with the public seed prefix. -/
theorem full_randomizerInput_eq_base (setup : Setup) (base : Bytes → HashOutput)
    (hne : setup.prf ≠ setup.publicSeed) (frame : Bytes) :
    full setup base (Hashing.randomizerInput setup.prf setup.publicSeed frame) =
      base (Hashing.randomizerInput setup.prf setup.publicSeed frame) := by
  let input := Hashing.randomizerInput setup.prf setup.publicSeed frame
  have unprogrammed : setup.warm input = none := by
    by_contra hmem
    obtain ⟨node, hnode⟩ := CanonicalGraph.Programming.cacheFrom_empty_canonical
      setup.publicSeed setup.table.1 (CanonicalGraph.fullOutput setup.table.1 setup.table.2)
      CanonicalGraph.Programming.order input hmem
    exact RandomizerGate.canonicalInput_ne_randomizerInput setup.publicSeed setup.prf
      setup.publicSeed setup.table.1 node frame hne hnode.symm
  change full setup base input = base input
  simp [full, unprogrammed]

/-- With the seeds and base table fixed, the stock memo is constant under every
choice of canonical cells and padding when the PRF seed differs from the public seed. -/
theorem stockMemo_eq_baseMemo (setup : Setup) (base : Bytes → HashOutput)
    (hne : setup.prf ≠ setup.publicSeed) :
    stockMemo setup base = baseMemo setup.prf setup.publicSeed base := by
  funext frame
  simp only [stockMemo, baseMemo, full_randomizerInput_eq_base setup base hne]

/-- Winning mass on the full canonical terminal instrument, starting with empty signing and
disclosure logs. The stock verifier and strong freshness test inspect the returned wire bytes. -/
noncomputable def fullWireWinMass {B : ℕ} {E : QReg}
    (a : Adversary B E (PublicKeyCore FIPS205.core)) (setup : Setup)
    (base : Bytes → HashOutput) : ℝ≥0∞ := by
  let W := QReg.of (Workspace B E)
  let e := QuantumComp₂.leafEquiv W (Game.Forgery × Game.SigningLog)
  letI : MeasurableSpace (List HashOutput × (Σ u, QuantumComp₂.Leaf W
    (Game.Forgery × Game.SigningLog) u)) := ⊤
  let program := wireProgram (a.main (Bridge.pkMap setup.pk)) []
  exact (fullTerminal QuantumGame.Address.bytes base (stockMemo setup base) setup
    .instruments program []).outcomeMeasure (a.initial.prod (SubState.basis ()))
      (wireAcceptanceEvent (fun leaf => (e.symm leaf).1) setup
        (fun leaf => Game.Fresh (e.symm leaf).2 (e.symm leaf).1) (fun _ => full setup base))

/-- The full canonical acceptance weight is at most one. -/
theorem fullWireWinMass_le_one {B : ℕ} {E : QReg}
    (a : Adversary B E (PublicKeyCore FIPS205.core)) (setup : Setup)
    (base : Bytes → HashOutput) :
    fullWireWinMass a setup base ≤ 1 := by
  let : MeasurableSpace (List HashOutput × (Σ u, QuantumComp₂.Leaf
      (QReg.of (Workspace B E)) (Game.Forgery × Game.SigningLog) u)) := ⊤
  unfold fullWireWinMass
  exact (measure_mono (Set.subset_univ _)).trans
    (DSubInstrument.outcomeMeasure_apply_univ_le_one _ _)

private theorem forgetLedger {A : Type} {L : Type} {Z : Type*} [Fintype A] (C : Z → Type)
    [∀ z, Fintype (C z)] [MeasurableSpace Z] [MeasurableSpace (L × Z)]
    (K : DSubInstrument A (L × Z) (fun z => C z.2)) (ρ : SubState A) (s : Set Z)
    (hs : MeasurableSet s) (ht : MeasurableSet (Prod.snd ⁻¹' s : Set (L × Z))) :
    K.outcomeMeasure ρ (Prod.snd ⁻¹' s) =
      (K.bind (fun b => DSubInstrument.ret C b.2)).outcomeMeasure ρ s := by
  rw [DSubInstrument.outcomeMeasure_apply _ _ ht, DSubInstrument.outcomeMeasure_bind,
    Measure.sum_apply _ hs]
  simp only [DSubInstrument.outcomeMeasure_ret, smul_apply, Measure.dirac_apply' _ hs,
    smul_eq_mul, DSubInstrument.matrix_post]
  rfl

attribute [local irreducible] DSubInstrument.outcomeMeasure

private theorem fullWireWinMass_eq_observe {B : ℕ} {E : QReg}
    (a : Adversary B E (PublicKeyCore FIPS205.core)) (setup : Setup) (base : Bytes → HashOutput) :
    let H := full setup base
    let R := fullWireRuntime (B := B) H (signingResult (stockMemo setup base) setup H)
    fullWireWinMass a setup base =
      observeResult (R.run₂ .instruments (fixedWireAdversary FIPS205.scheme
        (Bridge.skMap setup.sk) H (a.main (Bridge.pkMap setup.pk)) []))
        (a.initial.prod R.init) (accept H setup.pk) := by
  classical
  dsimp only
  let H := full setup base
  let memo := stockMemo setup base
  let R := fullWireRuntime (B := B) H (signingResult memo setup H)
  let W := QReg.of (Workspace B E)
  let G := Game.Forgery × Game.SigningLog
  let e := QuantumComp₂.leafEquiv W G
  let p := a.main (Bridge.pkMap setup.pk)
  let K := fullTerminal QuantumGame.Address.bytes base memo setup .instruments (wireProgram p []) []
  let ρ := a.initial.prod R.init
  let s : Set G := {z | HiddenVerifier.wireVerifyResult (QueryCache.ofFn (some ∘ H))
      setup.pk z.1.message z.1.signature = true ∧ Game.Fresh z.2 z.1}
  let : MeasurableSpace G := ⊤
  let : MeasurableSpace (Σ u, QuantumComp₂.Leaf W G u) := ⊤
  let : MeasurableSpace (List HashOutput × (Σ u, QuantumComp₂.Leaf W G u)) := ⊤
  have hs : MeasurableSet s := trivial
  have ht : MeasurableSet (e.symm ⁻¹' s) := trivial
  have hevent : wireAcceptanceEvent (fun leaf => (e.symm leaf).1) setup
      (fun leaf => Game.Fresh (e.symm leaf).2 (e.symm leaf).1) (fun _ => H) =
      Prod.snd ⁻¹' (e.symm ⁻¹' s) := by
    ext b
    unfold wireAcceptanceEvent
    exact and_comm
  change K.outcomeMeasure ρ (wireAcceptanceEvent (fun leaf => (e.symm leaf).1) setup
    (fun leaf => Game.Fresh (e.symm leaf).2 (e.symm leaf).1) (fun _ => H)) = _
  rw [hevent]
  calc
    _ = (R.run .instruments (wireProgram p [])).outcomeMeasure ρ (e.symm ⁻¹' s) := by
      rw [← bind_fullTerminal_ret_eq_run QuantumGame.Address.bytes base memo setup .instruments
        (wireProgram p []) []]
      exact @forgetLedger (Workspace B E × Unit) (List HashOutput) (Σ u, QuantumComp₂.Leaf W G u)
        _ (fun z => z.1 × Unit) _ ⊤ ⊤ K ρ (e.symm ⁻¹' s) ht trivial
    _ = (R.run₂ .instruments (wireProgram p [])).outcomeMeasure ρ s := by
      have eq := congrArg (fun μ : Measure G => μ s)
        (R.evalDist₂_eq_map .instruments (Measurable.of_discrete : Measurable e.symm)
          (wireProgram p []) a.initial)
      simpa only [QuantumRuntime.evalDist₂, QuantumRuntime.evalDist,
        Measure.map_apply Measurable.of_discrete hs] using eq.symm
    _ = _ := by
      rw [run_wireProgram_eq_fixedWireAdversary FIPS205.scheme (Bridge.skMap setup.sk) H _
        (fun msg => wireSign_full_eq_assemble setup base memo msg (fun _ => rfl))]
      rw [DSubInstrument.outcomeMeasure_apply _ _ hs, observeResult]
      apply tsum_congr
      intro z
      apply congrArg (_ * ·)
      by_cases hz : z ∈ s
      · rw [Set.indicator_of_mem hz]
        exact (ite_eq_left hz).symm
      · rw [Set.indicator_of_notMem hz]
        exact (ite_eq_right hz).symm

/-- For a fixed setup, weighting the stock wire outcome by strong acceptance gives the
accepting branch mass of the full terminal instrument. -/
theorem weightedAfterKeys_win_eq_fullWireWinMass {B : ℕ} {E : QReg}
    (a : Adversary B E (PublicKeyCore FIPS205.core)) (setup : Setup) (base : Bytes → HashOutput) :
    let run := weightedAfterKeys a (full setup base) (canonicalKeys setup)
    (∑' z, Pr{let y ← run}[y = z] *
       (z.2 * z.1.elim 0 (fun out => if Game.Wins out then 1 else 0))) =
      fullWireWinMass a setup base := by
  dsimp only
  rw [fullWireWinMass_eq_observe]
  simp only [weightedAfterKeys, simulateQ_map, tsum_prEvent_map_mul]
  let H := full setup base
  refine Eq.trans ?_ (observe_fixedWire H (signingResult (stockMemo setup base) setup H)
    (Bridge.skMap setup.sk) setup.pk (a.main (Bridge.pkMap setup.pk)) [] 0 0 a.initial).symm
  apply tsum_congr
  rintro ⟨o, w⟩
  cases o <;> rfl

open SLHDSA.SHAKE128s.CanonicalGraph (Cells Padding)

local notation "extendHashTable" => OracleComp.extendTable (R := fun _ : Bytes => HashOutput)

/-- The exact canonical winning-mass law holds on each finite domain containing every
canonical input and every input used by the wire analysis. -/
theorem advantage_eq_mean_fullWireWinMass_of_subset {B : ℕ} {E : QReg}
    (a : Adversary B E (PublicKeyCore FIPS205.core)) (D : Finset Bytes)
    (hc : canonicalDomain ⊆ D) (ha : analysisDomain FIPS205.scheme a ⊆ D) :
    letI : MeasurableSpace (Digest × Digest) := ⊤
    letI : MeasurableSpace ((D → HashOutput) × (Cells × Padding)) := ⊤
    advantage a = ∫⁻ seeds, ∫⁻ p,
      fullWireWinMass a ⟨seeds.1, seeds.2, p.2⟩ (extendHashTable D p.1)
        ∂𝒟[$ᵗ ((D → HashOutput) × (Cells × Padding))]
          ∂𝒟[$ᵗ (Digest × Digest)] := by
  classical
  let : MeasurableSpace (Digest × Digest) := ⊤
  let : MeasurableSpace ((D → HashOutput) × (Cells × Padding)) := ⊤
  let : MeasurableSpace (Option Game.Outcome × ℝ≥0∞) := ⊤
  rw [advantage_eq_canonical a D hc ha]
  simp only [lintegral_evalDist_eq_tsum, canonicalWeightedRun, tsum_prEvent_bind_mul]
  apply tsum_congr
  intro seeds
  apply congrArg (_ * ·)
  apply tsum_congr
  intro p
  apply congrArg (_ * ·)
  exact weightedAfterKeys_win_eq_fullWireWinMass a ⟨seeds.1, seeds.2, p.2⟩ (extendHashTable D p.1)

/-- The stock strong-forgery advantage equals the mean acceptance weight of the full canonical
terminal instrument with its table-derived memo. Key generation, signing, direct queries and
verification share one table. The expectation ranges over all setups. -/
theorem advantage_eq_mean_fullWireWinMass {B : ℕ} {E : QReg}
    (a : Adversary B E (PublicKeyCore FIPS205.core)) :
    let D := canonicalDomain ∪ analysisDomain FIPS205.scheme a
    letI : MeasurableSpace (Digest × Digest) := ⊤
    letI : MeasurableSpace ((D → HashOutput) × (Cells × Padding)) := ⊤
    advantage a = ∫⁻ seeds, ∫⁻ p,
      fullWireWinMass a ⟨seeds.1, seeds.2, p.2⟩ (extendHashTable D p.1)
        ∂𝒟[$ᵗ ((D → HashOutput) × (Cells × Padding))]
          ∂𝒟[$ᵗ (Digest × Digest)] :=
  advantage_eq_mean_fullWireWinMass_of_subset a _ Finset.subset_union_left Finset.subset_union_right

end SLHDSA.SHAKE128s.CanonicalOverlay
