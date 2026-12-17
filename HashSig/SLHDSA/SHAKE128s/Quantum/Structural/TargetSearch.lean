/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import HashSig.SLHDSA.SHAKE128s.Quantum.Structural.TableHybrid
public import HashSig.SLHDSA.SHAKE128s.Quantum.Classification.VerifierClassification
public import HashSig.SLHDSA.SHAKE128s.Quantum.Structural.ForgeryEvents
public import HashSig.SLHDSA.SHAKE128s.Quantum.Memo.SigningFrameDomain
import HashSig.SLHDSA.SHAKE128s.Quantum.Structural.MarkedVerifier
import HashSig.SLHDSA.SHAKE128s.Quantum.Structural.OffCanonicalTable
import HashSig.SLHDSA.SHAKE128s.Proof.CombinedCharge
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Tables.Overlay
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.OpenExperiment
import all HashSig.SLHDSA.SHAKE128s.Quantum.Structural.ForgeryEvents
import all HashSig.SLHDSA.SHAKE128s.Quantum.Memo.SigningFrameDomain

/-!
# Searching for a structural target in the canonical game

A structural query with a deviating payload has a single target at its own address.
A uniform base table can be sampled by patching a table that avoids these targets.
The signer never uses a targeted address on a publicly separated setup. The full
verifier is compared on the actual open run's output, with its additional classical
reads accounted for by a union bound on its fixed reference trace.
-/

public section

open Quantum OracleComp OracleSpec ProbabilityTheory MeasureTheory Matrix
open scoped ENNReal

namespace SLHDSA.SHAKE128s.CanonicalOverlay

open CanonicalTarget HiddenVerifier

variable {X : Type} [Fintype X] [DecidableEq X]
  {L : LocalSig} {Z : QReg → Type} {A : QReg}

local notation "extendHashTable" => OracleComp.extendTable (R := fun _ : Bytes => HashOutput)

private noncomputable def target? (setup : Setup) (input : Bytes) : Option Digest :=
  canonicalTarget setup.publicSeed setup.table.1 input

private def eligible (setup : Setup) (input : Bytes) : Prop :=
  (target? setup input).isSome

private noncomputable def target (setup : Setup) (input : Bytes) : Digest :=
  (target? setup input).getD 0

private theorem truncationMatch_iff (setup : Setup) (input : Bytes) (y : HashOutput) :
    truncationMatch (eligible setup) (target setup) input y ↔
      target? setup input = some (Hashing.truncate y) := by
  cases eq : target? setup input <;> simp [truncationMatch, eligible, target, eq, eq_comm]

private noncomputable def marks (setup : Setup) (D : Finset Bytes) (labels : D → HashOutput) :
    Set Bytes :=
  {input | ∃ h : input ∈ D, target? setup input = some (Hashing.truncate (labels ⟨input, h⟩))}

open Classical in
private theorem weight_marks_le (setup : Setup) (D : Finset Bytes) (input : Bytes) :
    (∑ labels : D → HashOutput, if input ∈ marks setup D labels then
      (Fintype.card (D → HashOutput) : ℝ≥0∞)⁻¹ else 0) ≤ (2 ^ 128 : ℝ≥0∞)⁻¹ := by
  classical
  by_cases h : input ∈ D
  · let x : D := ⟨input, h⟩
    have eq (labels : D → HashOutput) :
        input ∈ marks setup D labels ↔
          truncationMatch (eligible setup ∘ Subtype.val) (target setup ∘ Subtype.val) x
            (labels x) := by
      change (∃ h' : input ∈ D, target? setup input = some (Hashing.truncate (labels ⟨input, h'⟩)))
        ↔ _
      exact ⟨fun ⟨_, hm⟩ => (truncationMatch_iff _ _ _).mpr hm,
        fun hm => ⟨h, (truncationMatch_iff _ _ _).mp hm⟩⟩
    have bound := ENNReal.ofReal_le_ofReal
      (sum_indicator_truncationMatch_le (eligible setup ∘ Subtype.val)
        (target setup ∘ Subtype.val) x)
    rw [ENNReal.ofReal_sum_of_nonneg] at bound
    · simpa only [Set.indicator_apply, Set.mem_ofPred_eq, apply_ite ENNReal.ofReal,
        ENNReal.ofReal_zero, ENNReal.ofReal_inv_of_pos (by positivity : (0 : ℝ) < 2 ^ 128),
        ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
        ENNReal.ofReal_inv_of_pos (by positivity : (0 : ℝ) < Fintype.card (D → HashOutput)),
        ENNReal.ofReal_natCast, eq] using bound
    · intro labels _
      exact Set.indicator_nonneg (fun _ _ => by positivity) _
  · have none (labels : D → HashOutput) : input ∉ marks setup D labels :=
      fun ⟨hi, _⟩ => h hi
    simp [none]

private theorem target?_messageInput (setup : Setup)
    (separated : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    (nonce : Digest) (frame : Bytes) :
    target? setup (Hashing.messageInput nonce setup.pk frame) = none :=
  CombinedCharge.separated_of_not_possible setup.publicSeed setup.pk setup.table.1
    separated withinBounds_structural _ ⟨nonce, frame, rfl⟩

private theorem signingResult_eq_of_marks (setup : Setup)
    (separated : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    (D : Finset Bytes) (labels : D → HashOutput) (base patched : Bytes → HashOutput)
    (agree : ∀ input ∉ marks setup D labels, base input = patched input)
    (memo : Bytes → Digest) (served : List HashOutput) (request : Message) :
    signingResult memo setup (reference setup served base) request =
      signingResult memo setup (reference setup served patched) request := by
  unfold signingResult drawSigningDigest
  cases eq : request.frame with
  | none => rfl
  | some frame =>
    have h : Hashing.messageInput (memo frame) setup.pk frame ∉ marks setup D labels := by
      rintro ⟨_, hit⟩
      rw [target?_messageInput setup separated] at hit
      contradiction
    simp only [Option.map_some]
    unfold reference
    rw [agree _ h]

private def LogHit (setup : Setup) (base : Bytes → HashOutput) (marked : Set Bytes)
    (forge : Game.Forgery) : Prop :=
  ∃ input, (∃ entry ∈ wireVerifyLog (QueryCache.ofFn (some ∘ full setup base))
    setup.pk forge.message forge.signature, entry.1 = .inr input) ∧ input ∈ marked

private theorem logHit_congr (setup : Setup) (base patched : Bytes → HashOutput)
    (marked : Set Bytes) (forge : Game.Forgery)
    (agree : ∀ input ∉ marked, base input = patched input) :
    LogHit setup base marked forge ↔ LogHit setup patched marked forge := by
  apply wire_verify_hit_iff
  intro input away
  change full setup base input = full setup patched input
  unfold full
  rw [agree input away]

open Classical in
private theorem mean_logHitMass_le (setup : Setup) (base : Bytes → HashOutput)
    (run : DSubInstrument (A × Unit) (List HashOutput × (Σ B, Z B)) (fun b => b.2.1 × Unit))
    (initial : SubState (A × Unit)) (forge : (Σ B, Z B) → Game.Forgery)
    {K : Type} [Fintype K] (marked : K → Set Bytes) (weight : K → ℝ≥0∞) (density : ℝ≥0∞)
    (incidence : ∀ input, (∑ k, if input ∈ marked k then weight k else 0) ≤ density) :
    (∑ k, weight k *
      (let : MeasurableSpace (List HashOutput × (Σ B, Z B)) := ⊤
       run.outcomeMeasure initial
        {b | LogHit setup base (marked k) (forge b.2)})) ≤ Bridge.verifierCap * density := by
  classical
  let : MeasurableSpace (List HashOutput × (Σ B, Z B)) := ⊤
  let trace b := ENNReal.ofReal (run.branch b initial.matrix).trace.re
  have mass (k : K) : run.outcomeMeasure initial {b | LogHit setup base (marked k) (forge b.2)} =
      ∑' b, if LogHit setup base (marked k) (forge b.2) then trace b else 0 := by
    rw [DSubInstrument.outcomeMeasure_apply _ _ .of_discrete]
    refine tsum_congr fun b => ?_
    by_cases hb : LogHit setup base (marked k) (forge b.2) <;>
      simp [trace, hb]
  change (∑ k, weight k * run.outcomeMeasure initial
    {b | LogHit setup base (marked k) (forge b.2)}) ≤ _
  simp_rw [mass, ← ENNReal.tsum_mul_left]
  conv_lhs => rw [← tsum_fintype (L := .unconditional K)]
  rw [tsum_comm]
  simp only [tsum_fintype (L := .unconditional K)]
  calc
    _ = ∑' b, (∑ k, if LogHit setup base (marked k) (forge b.2) then weight k else 0) *
        trace b := by
      refine tsum_congr fun b => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by split <;> simp
    _ ≤ ∑' b, (Bridge.verifierCap * density) * trace b := by
      refine tsum_le_tsum fun b => mul_le_mul ?_ le_rfl bot_le bot_le
      exact sum_ite_wireVerifyLog_marked_le _ _ _ marked weight density incidence
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_left]
      have htrace : ENNReal.ofReal initial.matrix.trace.re ≤ 1 := by
        simpa using ENNReal.ofReal_le_ofReal initial.trace_re_le_one
      calc
        _ ≤ (Bridge.verifierCap * density) * 1 := mul_le_mul le_rfl
          ((run.isCPTNIFamily.tsum_ofReal_trace_re_le initial.posSemidef).trans htrace)
          bot_le bot_le
        _ = _ := mul_one _

open Classical in
/-- A patch comparison for a terminal instrument suffices to price structural
targets. The reference verifier reads the full table on the actual output. -/
theorem sum_uniformVerifierTargetHit_le_of_patch
    (setup : Setup) (separated : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    (D : Finset Bytes) (domain : canonicalDomain ⊆ D) (memo : Bytes → Digest)
    (run : (Bytes → HashOutput) →
      DSubInstrument (A × Unit) (List HashOutput × (Σ B, Z B)) (fun b => b.2.1 × Unit))
    (initial : SubState (A × Unit)) (forge : (Σ B, Z B) → Game.Forgery)
    (budget : ℝ≥0∞)
    (hybrid : ∀ (base : Bytes → HashOutput) (patched : (D → HashOutput) → Bytes → HashOutput)
      (marked : (D → HashOutput) → Set Bytes) (weight : (D → HashOutput) → ℝ≥0∞),
      (∀ k, weight k ≠ ⊤) →
      (∀ k inp, inp ∉ marked k → base inp = patched k inp) →
      (∀ inp, (∑ k, if inp ∈ marked k then weight k else 0) ≤ (2 ^ 128 : ℝ≥0∞)⁻¹) →
      (∀ k h request, signingResult memo setup (reference setup h base) request =
        signingResult memo setup (reference setup h (patched k)) request) →
      ∀ events : (D → HashOutput) → Set (List HashOutput × (Σ B, Z B)),
        let : MeasurableSpace (List HashOutput × (Σ B, Z B)) := ⊤
        let mass b k := (run b).outcomeMeasure initial (events k)
        (∑' k, weight k * mass (patched k) k) ^ (2⁻¹ : ℝ) ≤
          (∑' k, weight k * mass base k) ^ (2⁻¹ : ℝ) +
            budget * (4 * (2 ^ 128 : ℝ≥0∞)⁻¹) ^ (2⁻¹ : ℝ)) :
    let : MeasurableSpace (List HashOutput × (Σ B, Z B)) := ⊤
    (∑ table : D → HashOutput, (Fintype.card (D → HashOutput) : ℝ≥0∞)⁻¹ *
      (run (extendHashTable D table)
        ).outcomeMeasure initial {b | VerifierTargetHit setup (extendHashTable D table)
          (forge b.2)}) ≤
      (((Bridge.verifierCap : ℝ≥0∞) / 2 ^ 128) ^ (2⁻¹ : ℝ) +
        2 * budget / 2 ^ 64) ^ (2 : ℕ) := by
  classical
  intro _
  let predicate : D → HashOutput → Prop :=
    truncationMatch (eligible setup ∘ Subtype.val) (target setup ∘ Subtype.val)
  let Avoiding := ∀ inp : D, {y : HashOutput // ¬ predicate inp y}
  let weight (_ : D → HashOutput) := (Fintype.card (D → HashOutput) : ℝ≥0∞)⁻¹
  let hitMass table :=
    (run (extendHashTable D table)).outcomeMeasure
      initial {b | VerifierTargetHit setup (extendHashTable D table) (forge b.2)}
  let bound := (((Bridge.verifierCap : ℝ≥0∞) / 2 ^ 128) ^ (2⁻¹ : ℝ) +
      2 * budget / 2 ^ 64) ^ (2 : ℕ)
  change (∑ table, weight table * hitMass table) ≤ bound
  have law := average_truncationMatch_patch (eligible setup ∘ Subtype.val)
    (target setup ∘ Subtype.val) (fun (table : D → HashOutput) _ => hitMass table)
  dsimp only at law
  rw [show (∑ table, weight table * hitMass table) =
      ∑ base : Avoiding, (Fintype.card Avoiding : ℝ≥0∞)⁻¹ *
        ∑ labels, weight labels * hitMass (predicatePatch predicate base labels) from law]
  have avoids : Nonempty Avoiding := by
    change Nonempty (∀ inp : D, {y : HashOutput // ¬ predicate inp y})
    let : ∀ inp : D, Nonempty {y : HashOutput // ¬ predicate inp y} :=
      fun inp => truncationMatch_avoiding_nonempty _ _ inp
    infer_instance
  have sum_weight : (∑ _ : Avoiding, (Fintype.card Avoiding : ℝ≥0∞)⁻¹) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_ne_zero) (by finiteness)
  calc
    _ ≤ ∑ _ : Avoiding, (Fintype.card Avoiding : ℝ≥0∞)⁻¹ * bound := by
      refine Finset.sum_le_sum fun avoiding _ => mul_le_mul le_rfl ?_ bot_le bot_le
      let base := extendHashTable D (fun inp => (avoiding inp : HashOutput))
      let patched labels := extendHashTable D (predicatePatch predicate avoiding labels)
      have agree (labels : D → HashOutput) (input : Bytes) (away : input ∉ marks setup D labels) :
          base input = patched labels input := by
        by_cases h : input ∈ D
        · let inp : D := ⟨input, h⟩
          change extendHashTable D _ inp.val = extendHashTable D _ inp.val
          rw [OracleComp.extendTable_subtype, OracleComp.extendTable_subtype]
          apply (predicatePatch_eq_base_of_not predicate avoiding labels inp _).symm
          exact fun hm => away ⟨h, (truncationMatch_iff setup input (labels inp)).mp hm⟩
        · simp [base, patched, OracleComp.extendTable, h]
      have mark_iff (labels : D → HashOutput) (input : Bytes) :
          target? setup input = some (Hashing.truncate (patched labels input)) ↔
            input ∈ marks setup D labels := by
        have atMem (h : input ∈ D) :
            target? setup input = some (Hashing.truncate (patched labels input)) ↔
              target? setup input = some (Hashing.truncate (labels ⟨input, h⟩)) := by
          let inp : D := ⟨input, h⟩
          change target? setup input = some (Hashing.truncate (extendHashTable D _ inp.val)) ↔ _
          rw [OracleComp.extendTable_subtype]
          exact (truncationMatch_iff _ _ _).symm.trans
            ((predicatePatch_matches_iff predicate avoiding labels inp).trans
              (truncationMatch_iff _ _ _))
        exact ⟨fun ht =>
          let h := domain (mem_canonicalDomain_of_canonicalTarget_some ht)
          ⟨h, (atMem h).mp ht⟩, fun ⟨h, ht⟩ => (atMem h).mpr ht⟩
      let events labels : Set (List HashOutput × (Σ B, Z B)) :=
        {b | LogHit setup base (marks setup D labels) (forge b.2)}
      have massEq (labels : D → HashOutput) :
          hitMass (predicatePatch predicate avoiding labels) =
            (run (patched labels)
              ).outcomeMeasure initial (events labels) := by
        unfold hitMass events
        congr 1
        ext b
        change VerifierTargetHit setup (patched labels) (forge b.2) ↔ _
        have h := (logHit_congr setup base (patched labels) (marks setup D labels)
          (forge b.2) (agree labels)).symm
        apply Iff.trans _ h
        unfold VerifierTargetHit LogHit
        exact exists_congr fun input => and_congr_right' (mark_iff labels input)
      have compared := hybrid base patched (marks setup D) weight
        (fun _ => by unfold weight; finiteness) agree (weight_marks_le setup D)
        (fun labels => signingResult_eq_of_marks setup separated D labels base (patched labels)
          (agree labels) memo)
        events
      dsimp only at compared
      simp_rw [tsum_fintype] at compared
      have terminal := mean_logHitMass_le setup base (run base) initial forge
        (marks setup D) weight (2 ^ 128)⁻¹ (weight_marks_le setup D)
      have rootRate : (4 * (2 ^ 128 : ℝ≥0∞)⁻¹) ^ (2⁻¹ : ℝ) = 2 / 2 ^ 64 := by
        have square : 4 * (2 ^ 128 : ℝ≥0∞)⁻¹ = (2 / 2 ^ 64 : ℝ≥0∞) ^ (2 : ℕ) := by
          apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
          norm_num
        rw [square, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num
      let mean := ∑ labels, weight labels *
        (run (patched labels)
          ).outcomeMeasure initial (events labels)
      have root : mean ^ (2⁻¹ : ℝ) ≤
          ((Bridge.verifierCap : ℝ≥0∞) / 2 ^ 128) ^ (2⁻¹ : ℝ) +
            2 * budget / 2 ^ 64 := by
        refine compared.trans (add_le_add ?_ ?_)
        · rw [div_eq_mul_inv]
          exact ENNReal.rpow_le_rpow terminal (by norm_num)
        · rw [rootRate, div_eq_mul_inv, div_eq_mul_inv]
          exact le_of_eq (by ac_rfl)
      simp_rw [massEq]
      change mean ≤ bound
      calc
        _ = (mean ^ (2⁻¹ : ℝ)) ^ (2 : ℕ) := by
          rw [← ENNReal.rpow_natCast, Nat.cast_ofNat, rpow_inv_two_rpow_two]
        _ ≤ _ := pow_le_pow_left' root 2
    _ = _ := by rw [← Finset.sum_mul, sum_weight, one_mul]

open Classical in
/-- On the canonical open run, a uniformly sampled base table lets the full stock
verifier find a structural target with a Grover-type bound. Each direct call
charges a root term and each additional classical verifier read charges an
address incidence. The bound is independent of the finite direct-query window. -/
theorem sum_uniformVerifierTargetHit_le (I : L.Interp) (address : X → Bytes)
    (setup : Setup) (separated : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    (D : Finset Bytes) (domain : canonicalDomain ⊆ D) (memo : Bytes → Digest)
    (x : QuantumComp L (referenceSpec X) Z A) (served : List HashOutput)
    (initial : SubState (A × Unit)) (forge : (Σ B, Z B) → Game.Forgery)
    (q : ℕ) (cap : x.IsQueryBoundAt (.inl ()) q) :
    let : MeasurableSpace (List HashOutput × (Σ B, Z B)) := ⊤
    (∑ table : D → HashOutput, (Fintype.card (D → HashOutput) : ℝ≥0∞)⁻¹ *
      (referenceTerminal address (extendHashTable D table) memo I setup x served
        ).outcomeMeasure initial {b | VerifierTargetHit setup (extendHashTable D table)
          (forge b.2)}) ≤
      (((Bridge.verifierCap : ℝ≥0∞) / 2 ^ 128) ^ (2⁻¹ : ℝ) +
        2 * (q : ℝ≥0∞) / 2 ^ 64) ^ (2 : ℕ) := by
  refine sum_uniformVerifierTargetHit_le_of_patch setup separated D domain memo
    (fun b => referenceTerminal address b memo I setup x served) initial forge q ?_
  intro base patched marked weight _ agree incidence sign events
  exact rpow_inv_two_meanPatchedOutcome_le I address setup memo base patched marked weight _
    agree incidence sign events x served initial q cap

open QuantumGame RandomizerGate
open SLHDSA.SHAKE128s.CanonicalGraph (Cells Padding)

/-- Lift a uniform table estimate through the independent randomizer and label draws. -/
theorem meanIndependentMemoMass_le_of_tables (D : Finset Bytes)
    (mass : Setup → (Bytes → HashOutput) → (Bytes → Digest) → ℝ≥0∞) (bound : ℝ≥0∞)
    (tableBound : ∀ (seed : Digest) (labels : Cells × Padding) memo,
      (∑ table : closeRandomizerDomain D → HashOutput,
        (Fintype.card (closeRandomizerDomain D → HashOutput) : ℝ≥0∞)⁻¹ *
          mass ⟨seed, seed, labels⟩ (extendHashTable (closeRandomizerDomain D) table) memo) ≤
        bound) :
    meanIndependentMemoMass D mass ≤ bound := by
  classical
  let : MeasurableSpace Digest := ⊤
  let : MeasurableSpace (suffixDomain D → HashOutput) := ⊤
  let : MeasurableSpace (closeRandomizerDomain D → HashOutput) := ⊤
  let : MeasurableSpace (Cells × Padding) := ⊤
  let : MeasurableSpace (Digest × MemoDraw D) := ⊤
  let draw : ProbComp (Digest × MemoDraw D) := do
    let seed ← $ᵗ Digest
    let tape ← $ᵗ (suffixDomain D → HashOutput)
    let labels ← $ᵗ (Cells × Padding)
    let table ← $ᵗ (closeRandomizerDomain D → HashOutput)
    pure (seed, tape, table, labels)
  have law : commonMemoDraw D =ᵈ draw := by
    unfold commonMemoDraw draw
    refine EvalDistEq.bind_right _ (fun seed => EvalDistEq.bind_right _ (fun tape => ?_))
    exact EvalDistEq.bind_bind_swap _ _ (fun table labels => pure (seed, tape, table, labels))
  unfold meanIndependentMemoMass
  dsimp only
  rw [law.evalDist_eq]
  unfold draw
  rw [lintegral_evalDist_bind_of_discrete _ _ .of_discrete]
  calc
    _ ≤ ∫⁻ _ : Digest, bound ∂𝒟[$ᵗ Digest] := by
      refine lintegral_mono fun seed => ?_
      rw [lintegral_evalDist_bind_of_discrete _ _ .of_discrete]
      calc
        _ ≤ ∫⁻ _ : suffixDomain D → HashOutput, bound
            ∂𝒟[$ᵗ (suffixDomain D → HashOutput)] := by
          refine lintegral_mono fun tape => ?_
          rw [lintegral_evalDist_bind_of_discrete _ _ .of_discrete]
          calc
            _ ≤ ∫⁻ _ : Cells × Padding, bound ∂𝒟[$ᵗ (Cells × Padding)] := by
              refine lintegral_mono fun labels => ?_
              rw [lintegral_evalDist_eq_tsum, tsum_prEvent_bind_mul]
              simp_rw [tsum_prEvent_pure_mul]
              simp only [SampleableType.prEvent_uniformSample_eq_singleton, tsum_fintype]
              exact tableBound seed labels _
            _ = _ := by simp only [lintegral_const, evalDist_apply_univ_eq_one, mul_one]
        _ = _ := by simp only [lintegral_const, evalDist_apply_univ_eq_one, mul_one]
    _ = _ := by simp only [lintegral_const, evalDist_apply_univ_eq_one, mul_one]

variable {B : ℕ} {E : QReg}

/-- Structural target matches on the independent-memo sampler cost one
addressed search, including the classical reads made during verification. -/
theorem meanPrefixSeparatedVerifierTargetHitMass_le
    (a : Adversary B E (PublicKeyCore FIPS205.core)) (D : Finset Bytes)
    (domain : canonicalDomain ⊆ D) (q s : ℕ) (cap : ∀ pk, (a.main pk).Within q s) :
    meanPrefixSeparatedVerifierTargetHitMass a D ≤
      ((Bridge.verifierCap / 2 ^ 128 : ℝ≥0∞) ^ (2⁻¹ : ℝ) +
            2 * (q : ℝ≥0∞) / 2 ^ 64) ^ (2 : ℕ) := by
  classical
  unfold meanPrefixSeparatedVerifierTargetHitMass
  apply meanIndependentMemoMass_le_of_tables
  intro seed labels memo
  let setup : Setup := ⟨seed, seed, labels⟩
  change (∑ table : closeRandomizerDomain D → HashOutput,
    (Fintype.card (closeRandomizerDomain D → HashOutput) : ℝ≥0∞)⁻¹ *
      (if ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root) then
        openWireTargetHitMass a setup (extendHashTable _ table) memo else 0)) ≤ _
  by_cases separated : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root)
  · simp only [ite_eq_left separated]
    have hit := sum_uniformVerifierTargetHit_le .instruments QuantumGame.Address.bytes
      setup separated (closeRandomizerDomain D) (domain.trans (subset_closeRandomizerDomain D))
      memo (program a setup.pk) [] (a.initial.prod (SubState.basis ()))
      (fun leaf => (wireOutput B E leaf).1) q (wireProgram_queryBound _ [] (cap _))
    simpa only [openWireTargetHitMass, openWireMass]
      using hit
  · simp only [ite_eq_right separated, mul_zero, Finset.sum_const_zero, zero_le]

/-- Stock strong-forgery advantage in terms of the fresh covered-digest event.
The finite table domain may include any additional raw addresses needed to
observe the digest event. The structural, unopened-verifier and randomizer
charges are independent of that domain. -/
theorem advantage_le_freshCoveredDigestMass
    (a : Adversary B E (PublicKeyCore FIPS205.core)) (D : Finset Bytes)
    (canonical : canonicalDomain ⊆ D) (wire : analysisDomain FIPS205.scheme a ⊆ D)
    (q s : ℕ) (cap : ∀ pk, (a.main pk).Within q s) :
    advantage a ≤
      ((meanPrefixSeparatedFreshCoveredDigestMass a D +
          ((Bridge.verifierCap / 2 ^ 128 : ℝ≥0∞) ^ (2⁻¹ : ℝ) +
            2 * (q : ℝ≥0∞) / 2 ^ 64) ^ (2 : ℕ) +
          (Bridge.verifierCap : ℝ≥0∞) / 2 ^ 128 + ((s : ℝ≥0∞) + 1) / 2 ^ 128) ^ (2⁻¹ : ℝ) +
        2 * (q : ℝ≥0∞) / 2 ^ 64) ^ (2 : ℕ) +
        (1 / ((2 ^ 128 : ℕ) : ℝ≥0∞) + 1 / ((2 ^ 165 : ℕ) : ℝ≥0∞)) := by
  have split := meanPrefixSeparatedFullVerifierNoHitWinMass_le_targetHit_add_freshCovered a D
  have target := meanPrefixSeparatedVerifierTargetHitMass_le a D canonical q s cap
  refine (advantage_le_jointFullVerifierNoHitWinMass a D canonical wire q s cap).trans ?_
  gcongr
  exact split.trans ((add_le_add target le_rfl).trans_eq (add_comm _ _))

end SLHDSA.SHAKE128s.CanonicalOverlay
