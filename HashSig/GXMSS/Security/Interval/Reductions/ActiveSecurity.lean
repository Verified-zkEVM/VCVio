/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import VCVio.CryptoFoundations.IncomparableEncoding.NonMaximum
public import HashSig.GXMSS.Security.Interval.Reductions.ChainHybrid
public import HashSig.GXMSS.Security.Interval.Reductions.ChainCollision
import all HashSig.GXMSS.Security.Interval.Reductions.ChainSource
import all HashSig.GXMSS.Security.Interval.Reductions.ChainPrograms
import HashSig.GXMSS.Security.Interval.Reductions.SplicedView
import HashSig.GXMSS.Security.Interval.Reductions.SourcePartition
import HashSig.GXMSS.Security.Auxiliary.ChainSelection

/-!
# Native active interval security bounds

An active forgery in the chain remainder selects a unique epoch, chain and cut. The inverse
probability of guessing them gives the PRE coefficient. The UD coefficient also counts
the steps of the chain hybrid. See DKKW25, Theorem 1, Games 5–6.

The core bound assumes that each emitted codeword has a nonmaximum digit and that the width
and chain count are positive. The query bound counts every signing request. The source event
uses the original signing history, including failed requests.
-/

public section
namespace GXMSS.Interval.Unforgeability
open IncomparableEncoding ENNReal OracleComp OracleSpec TweakableHash
  GXMSS.Reductions GXMSS.Interval.Reductions GXMSS.Interval.Reductions.Chain
  GXMSS.IntervalMerkle SyncSignatureAlg
variable {PP T X H M R : Type} {h w v : ℕ}

private def activeOffset (I : NonemptyInterval (Fin (2 ^ h))) (epoch : Fin (2 ^ h))
    (he : epoch ∈ I) :
    Fin ((I.snd : ℕ) - (I.fst : ℕ) + 1) :=
  ⟨epoch.val - (I.fst : ℕ), by
    have ho := I.fst_le_snd
    simp only [NonemptyInterval.mem_def, Fin.le_iff_val_le_val] at he ho
    omega⟩

private theorem activeGuess_offset (I : NonemptyInterval (Fin (2 ^ h))) (epoch : Fin (2 ^ h))
    (he : epoch ∈ I) (chain : Fin v) (position : Fin (2 ^ w - 1)) :
    activeGuess I (activeOffset I epoch he, chain, position) = (epoch, chain, position) := by
  have hlo := he.1
  simp only [Fin.le_iff_val_le_val] at hlo
  apply Prod.ext
  · apply Fin.ext
    simp only [activeGuess, activeEpoch, activeOffset]
    omega
  · rfl

private theorem activeGuess_injective (I : NonemptyInterval (Fin (2 ^ h))) :
    Function.Injective (activeGuess I : ActiveSelector I w v → Guess h w v) := by
  rintro ⟨offset, chain, position⟩ ⟨offset', chain', position'⟩ heq
  have hoffset : offset = offset' := activeEpoch_injective I (congrArg Guess.epoch heq)
  have hchain : chain = chain' := congrArg Guess.chain heq
  have hposition : position = position' := congrArg Guess.position heq
  simp only [hoffset, hchain, hposition]

private theorem selectedCut_singleton_of_active
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (I : NonemptyInterval (Fin (2 ^ h))) (out : ChainSpliceResult PP H M R h v)
    (he : let forgery := out.forgery; forgery.1 ∈ I)
    (hex : ∃ target : Guess h w v, intervalSelectedCut enc target out = true) :
    ∃ target : ActiveSelector I w v, ∀ selector : ActiveSelector I w v,
      intervalSelectedCut enc (activeGuess I selector) out = true ↔ selector = target := by
  obtain ⟨guess, hguess⟩ := hex
  rcases out with ⟨pk, sk, ⟨epoch, message, signature⟩, history⟩
  dsimp only at he
  have hunique (i : Fin v) (n : ℕ)
      (hfilter : ∀ g, intervalSelectedCut enc g
        ⟨pk, sk, (epoch, message, signature), history⟩ = true ↔
          Guess.epoch g = epoch ∧ Guess.chain g = i ∧
            (Guess.position g).val + 1 = n) :
      ∃ target : ActiveSelector I w v, ∀ selector : ActiveSelector I w v,
        intervalSelectedCut enc (activeGuess I selector)
          ⟨pk, sk, (epoch, message, signature), history⟩ = true ↔ selector = target := by
    obtain ⟨hgEpoch, hgChain, hgPos⟩ := (hfilter guess).mp hguess
    let pos := Guess.position guess
    let target : ActiveSelector I w v := (activeOffset I epoch he, i, pos)
    have ht : activeGuess I target = (epoch, i, pos) := activeGuess_offset I epoch he i pos
    refine ⟨target, ?_⟩
    intro selector
    rw [hfilter]
    constructor
    · rintro ⟨hepoch, hchain, hposition⟩
      apply activeGuess_injective I
      rw [ht]
      rcases hg : activeGuess I selector with ⟨ep, ci, pi⟩
      simp only [hg, Guess.epoch, Guess.chain, Guess.position] at hepoch hchain hposition
      have hpos : pi = pos := by
        apply Fin.ext
        change pi.val + 1 = n at hposition
        change pos.val + 1 = n at hgPos
        omega
      exact Prod.ext hepoch (Prod.ext hchain hpos)
    · intro hs
      subst selector
      simp only [ht, Guess.epoch, Guess.chain, Guess.position, true_and]
      exact hgPos
  cases hentry : history epoch with
  | none =>
    cases hword : enc.encode pk.seed message signature.randomizer epoch with
    | none => simp [intervalSelectedCut, hentry, hword] at hguess
    | some word =>
      cases hi : findNonMaximum word with
      | none => simp [intervalSelectedCut, hentry, hword, hi] at hguess
      | some i => exact hunique i (2 ^ w - 1) (by
          intro g; simp [intervalSelectedCut, hentry, hword, hi])
  | some entry =>
    rcases entry with ⟨first, answer⟩
    cases answer with
    | none =>
      cases hword : enc.encode pk.seed message signature.randomizer epoch with
      | none => simp [intervalSelectedCut, hentry, hword] at hguess
      | some word =>
        cases hi : findNonMaximum word with
        | none => simp [intervalSelectedCut, hentry, hword, hi] at hguess
        | some i => exact hunique i (2 ^ w - 1) (by
            intro g; simp [intervalSelectedCut, hentry, hword, hi])
    | some honest =>
      cases hh : enc.encode pk.seed first honest.randomizer epoch with
      | none => simp [intervalSelectedCut, hentry, hh] at hguess
      | some honestWord =>
        cases hf : enc.encode pk.seed message signature.randomizer epoch with
        | none => simp [intervalSelectedCut, hentry, hh, hf] at hguess
        | some forgedWord =>
          cases hi : findLt forgedWord honestWord with
          | none => simp [intervalSelectedCut, hentry, hh, hf, hi] at hguess
          | some i => exact hunique i (honestWord i).val (by
              intro g; simp [intervalSelectedCut, hentry, hh, hf, hi])

private theorem remainder_selected_singleton
    [SampleableType H] [SampleableType R]
    [DecidableEq H] [DecidableEq M] [DecidableEq R]
    [DecidableEq (GXMSS.Signature R H h v)] [NeZero (2 ^ w - 1)]
    (P : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K : ℕ)
    (I : NonemptyInterval (Fin (2 ^ h)))
    (hnonmax : enc.NoMaximumOutput) (fillers : Fillers I H) (out : ChainSpliceResult PP H M R h v)
    (hrem : intervalChainRemainderObservation P enc K I fillers out = true) :
    ∃ target : ActiveSelector I w v, ∀ selector : ActiveSelector I w v,
      intervalSelectedChainObservation P enc K I fillers (activeGuess I selector) out = true ↔
        selector = target := by
  rcases out with ⟨pk, sk, ⟨epoch, message, signature⟩, history⟩
  have hparts := hrem
  simp only [intervalChainRemainderObservation, Bool.and_eq_true] at hparts
  obtain ⟨⟨⟨hactive, _⟩, _⟩, hcut⟩ := hparts
  cases hw : enc.encode pk.seed message signature.randomizer epoch with
  | none => simp [activeMatchingEvent, hw] at hactive
  | some word =>
    have he : epoch ∈ I := by
      simp only [activeMatchingEvent, hw, Bool.and_eq_true] at hactive
      exact (of_decide_eq_true hactive.2).1
    have hex : ∃ target : Guess h w v,
        intervalSelectedCut enc target ⟨pk, sk, (epoch, message, signature), history⟩ = true := by
      have hnonSuccess
          (hs : history epoch = none ∨ ∃ first, history epoch = some (first, none)) :
          ∃ target : Guess h w v,
            intervalSelectedCut enc target
              ⟨pk, sk, (epoch, message, signature), history⟩ = true := by
        obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp
          (enc.findNonMaximum_isSome hnonmax hw)
        have hn : 0 < 2 ^ w - 1 := Nat.pos_of_ne_zero (NeZero.ne _)
        let position : Fin (2 ^ w - 1) := ⟨2 ^ w - 2, by omega⟩
        refine ⟨(epoch, i, position), ?_⟩
        rcases hs with hs | ⟨first, hs⟩ <;>
          simp [intervalSelectedCut, hs, hw, hi, Guess.epoch, Guess.chain,
            position, show 2 ^ w - 2 + 1 = 2 ^ w - 1 by omega]
      cases hs : history epoch with
      | none => exact hnonSuccess (Or.inl hs)
      | some entry =>
        rcases entry with ⟨first, answer⟩
        cases answer with
        | none => exact hnonSuccess (Or.inr ⟨first, hs⟩)
        | some honest =>
          have hsource : forgedEpochSource
              (⟨pk, sk, (epoch, message, signature), history⟩ : ChainSpliceResult PP H M R h v) =
              .successful first honest := by simp [forgedEpochSource, hs]
          cases hh : enc.encode pk.seed first honest.randomizer epoch with
          | none => simp [designatedCutHolds, hsource, hh] at hcut
          | some honestWord =>
            cases hi : findLt word honestWord with
            | none => simp [designatedCutHolds, hsource, hh, hw, hi] at hcut
            | some i =>
              have hsmall := findLt_sound hi
              have hpos : 0 < (honestWord i).val := by omega
              let position : Fin (2 ^ w - 1) :=
                ⟨(honestWord i).val - 1, by have := (honestWord i).isLt; omega⟩
              refine ⟨(epoch, i, position), ?_⟩
              simp [intervalSelectedCut, hs, hh, hw, hi, Guess.epoch, Guess.chain,
                position, show (honestWord i).val - 1 + 1 =
                  (honestWord i).val by omega]
    obtain ⟨target, htarget⟩ := selectedCut_singleton_of_active enc I
      ⟨pk, sk, (epoch, message, signature), history⟩ he hex
    exact ⟨target, fun selector => by
      simpa only [intervalSelectedChainObservation, hrem, Bool.true_and] using htarget selector⟩

private theorem activeGuess_probability
    [SampleableType H] [SampleableType R]
    [DecidableEq H] [DecidableEq M] [DecidableEq R]
    [DecidableEq (GXMSS.Signature R H h v)] [NeZero v] [NeZero (2 ^ w - 1)]
    (P : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K : ℕ)
    (I : NonemptyInterval (Fin (2 ^ h)))
    (hnonmax : enc.NoMaximumOutput) (fillers : Fillers I H) (out : ChainSpliceResult PP H M R h v) :
    letI : NeZero ((I.snd : ℕ) - (I.fst : ℕ) + 1) := ⟨by omega⟩
    Pr{let selector ← ($ᵗ (ActiveSelector I w v) : ProbComp (ActiveSelector I w v))}[
      intervalSelectedChainObservation P enc K I fillers (activeGuess I selector) out = true] =
      if intervalChainRemainderObservation P enc K I fillers out = true then
        (Fintype.card (ActiveSelector I w v) : ℝ≥0∞)⁻¹ else 0 := by
  let : NeZero ((I.snd : ℕ) - (I.fst : ℕ) + 1) := ⟨by omega⟩
  by_cases hwin : intervalChainRemainderObservation P enc K I fillers out = true
  · obtain ⟨target, htarget⟩ := remainder_selected_singleton P enc K I hnonmax fillers out hwin
    simp only [hwin, ite_true]
    rw [prEvent_congr _ _ _ htarget]
    exact SampleableType.prEvent_uniformSample_eq_singleton target
  · simp only [hwin]
    apply (SampleableType.prEvent_uniformSample_eq_zero_iff _).2
    intro selector hselected
    simp only [intervalSelectedChainObservation, Bool.and_eq_true] at hselected
    exact hwin hselected.1

private noncomputable def activeSource
    [SampleableType H] [SampleableType R] [DecidableEq H]
    (P : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K : ℕ)
    (I : NonemptyInterval (Fin (2 ^ h)))
    (A : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v)) : ProbComp (Fillers I H × ChainSpliceResult PP H M R h v) := do
  let pp ← TweakableHash.seedGen P.thf
  let fillers ← sampleFillers I H
  let starts ← GXMSS.sampleStarts H h v
  let (pk, sk) := intervalKeys P I pp starts fillers
  let (publicKey, forgery, history) ← (intervalScheme P enc K I).interactionWithKeys A pk sk
  pure (fillers, ⟨publicKey, sk.complete, forgery, history⟩)

private theorem activeRemainder_mass_eq_source
    [SampleableType H] [SampleableType R]
    [DecidableEq H] [DecidableEq M] [DecidableEq R]
    [DecidableEq (GXMSS.Signature R H h v)]
    (P : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K : ℕ)
    (I : NonemptyInterval (Fin (2 ^ h)))
    (A : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v)) :
    𝒟[activeRemainderExperiment P enc K I A] {true} =
      𝒟[(fun z => intervalChainRemainderObservation P enc K I z.1 z.2) <$>
        activeSource P enc K I A] {true} := by
  let : MeasurableSpace PP := ⊤
  unfold activeRemainderExperiment activeSource
  rw [GXMSS.Interval.interactionWithSecretKey_eq_viewFromKeys]
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
  apply evalDist_bind_apply_congr_of_support _ _ _ (measurableSet_singleton true)
  intro pp _
  exact congrArg (fun d : MeasureTheory.Measure Bool => d {true})
    (evalDist_bind_bind_swap (GXMSS.sampleStarts H h v) (sampleFillers I H) _)

private theorem selectedSource_mass_eq_source
    [SampleableType H] [SampleableType R]
    [DecidableEq H] [DecidableEq M] [DecidableEq R]
    [DecidableEq (GXMSS.Signature R H h v)]
    (P : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K : ℕ)
    (I : NonemptyInterval (Fin (2 ^ h)))
    (hv : 0 < v) (hw : 0 < w)
    (A : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v)) :
    letI : NeZero v := ⟨Nat.ne_of_gt hv⟩
    letI : NeZero (2 ^ w - 1) := ⟨by
      have := Nat.one_lt_two_pow (by omega : w ≠ 0); omega⟩
    letI : NeZero ((I.snd : ℕ) - (I.fst : ℕ) + 1) := ⟨by omega⟩
    𝒟[selectedSourceExperiment P enc K I hv hw A] {true} =
      𝒟[do
        let (fillers, out) ← activeSource P enc K I A
        let selector ← ($ᵗ (ActiveSelector I w v) : ProbComp (ActiveSelector I w v))
        pure (intervalSelectedChainObservation P enc K I fillers (activeGuess I selector) out)]
        {true} := by
  let : NeZero v := ⟨Nat.ne_of_gt hv⟩
  let : NeZero (2 ^ w - 1) := ⟨by
    have := Nat.one_lt_two_pow (by omega : w ≠ 0); omega⟩
  let : NeZero ((I.snd : ℕ) - (I.fst : ℕ) + 1) := ⟨by omega⟩
  let : MeasurableSpace PP := ⊤
  unfold selectedSourceExperiment jointOuterDraw fixedSelectedSourceProgram activeSource
  simp only [bind_assoc, pure_bind]
  apply evalDist_bind_apply_congr_of_support _ _ _ (measurableSet_singleton true)
  intro pp _
  let source : ProbComp (Fillers I H × ChainSpliceResult PP H M R h v) := do
    let fillers ← sampleFillers I H
    let starts ← GXMSS.sampleStarts H h v
    let (pk, sk) := intervalKeys P I pp starts fillers
    let (publicKey, forgery, history) ← (intervalScheme P enc K I).interactionWithKeys A pk sk
    pure (fillers, ⟨publicKey, sk.complete, forgery, history⟩)
  have hswap := evalDist_bind_bind_swap
    ($ᵗ (ActiveSelector I w v) : ProbComp (ActiveSelector I w v)) source
    (fun selector z => pure
      (intervalSelectedChainObservation P enc K I z.1 (activeGuess I selector) z.2))
  simp only [source, bind_assoc] at hswap
  refine Eq.trans ?_ (congrArg (fun d : MeasureTheory.Measure Bool => d {true}) hswap)
  congr 1

private theorem selectedSource_mass_eq_inverse_mul_remainder
    [SampleableType H] [SampleableType R]
    [DecidableEq H] [DecidableEq M] [DecidableEq R]
    [DecidableEq (GXMSS.Signature R H h v)]
    (P : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K : ℕ)
    (I : NonemptyInterval (Fin (2 ^ h)))
    (hv : 0 < v) (hw : 0 < w) (hnonmax : enc.NoMaximumOutput)
    (A : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v)) :
    𝒟[selectedSourceExperiment P enc K I hv hw A] {true} =
      (activeChainPositionCount I w v : ℝ≥0∞)⁻¹ *
        𝒟[activeRemainderExperiment P enc K I A] {true} := by
  let : NeZero v := ⟨Nat.ne_of_gt hv⟩
  let : NeZero (2 ^ w - 1) := ⟨by
    have := Nat.one_lt_two_pow (by omega : w ≠ 0); omega⟩
  let : NeZero ((I.snd : ℕ) - (I.fst : ℕ) + 1) := ⟨by omega⟩
  let : MeasurableSpace (Fillers I H × ChainSpliceResult PP H M R h v) := ⊤
  let source := activeSource P enc K I A
  let obs := fun z : Fillers I H × ChainSpliceResult PP H M R h v =>
    intervalChainRemainderObservation P enc K I z.1 z.2
  let c : ℝ≥0∞ := (Fintype.card (ActiveSelector I w v) : ℝ≥0∞)⁻¹
  have hconditional (z : Fillers I H × ChainSpliceResult PP H M R h v) :
      𝒟[do
        let selector ← ($ᵗ (ActiveSelector I w v) : ProbComp (ActiveSelector I w v))
        pure (intervalSelectedChainObservation P enc K I z.1 (activeGuess I selector) z.2)]
        {true} = if obs z = true then c else 0 := by
    have hprob := activeGuess_probability P enc K I hnonmax z.1 z.2
    have hobs : Pr{let selector ←
        ($ᵗ (ActiveSelector I w v) : ProbComp (ActiveSelector I w v))}[
        intervalSelectedChainObservation P enc K I z.1 (activeGuess I selector) z.2 = true] =
        𝒟[(fun selector => intervalSelectedChainObservation P enc K I z.1
          (activeGuess I selector) z.2) <$>
          ($ᵗ (ActiveSelector I w v) : ProbComp (ActiveSelector I w v))] {true} := by
      exact (prEvent_map _ _ (fun b => b = true)).symm.trans
        (prEvent_eq_evalDist_singleton _ true)
    rw [hobs] at hprob
    simpa only [obs, c, map_eq_bind_pure_comp, Function.comp_def] using hprob
  rw [selectedSource_mass_eq_source, activeRemainder_mass_eq_source]
  change 𝒟[source >>= _] {true} = _ * 𝒟[obs <$> source] {true}
  rw [evalDist_bind_of_discrete,
    MeasureTheory.Measure.bind_apply (measurableSet_singleton true)
      Measurable.of_discrete.aemeasurable]
  simp_rw [hconditional]
  have hfun : (fun z => if obs z = true then c else 0) =
      ({z | obs z = true} : Set _).indicator (fun _ => c) := by
    funext z
    by_cases hz : obs z = true <;> simp [hz]
  rw [hfun, MeasureTheory.lintegral_indicator_const MeasurableSet.of_discrete,
    evalDist_map_apply source Measurable.of_discrete (measurableSet_singleton true)]
  simp only [c, activeSelector_card]
  rfl

/-- Exact active-selector accounting for the actual interval remainder. The inclusive epoch
length, chain count and positive chain-position count form the finite factor; no source mass
is conditioned on termination or successful signing. -/
private theorem activeRemainderMass_eq_selectorCount_mul_selectedSourceMass
    [SampleableType H] [SampleableType R]
    [DecidableEq H] [DecidableEq M] [DecidableEq R]
    [DecidableEq (GXMSS.Signature R H h v)]
    (P : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K : ℕ)
    (I : NonemptyInterval (Fin (2 ^ h)))
    (hv : 0 < v) (hw : 0 < w)
    (hnonmax : enc.NoMaximumOutput)
    (A : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v)) :
    𝒟[activeRemainderExperiment P enc K I A] {true} =
      (activeChainPositionCount I w v : ℝ≥0∞) *
        𝒟[selectedSourceExperiment P enc K I hv hw A] {true} := by
  have hn : 0 < 2 ^ w - 1 := by
    have := Nat.one_lt_two_pow (by omega : w ≠ 0); omega
  have hc : 0 < activeChainPositionCount I w v := by
    unfold activeChainPositionCount activeEpochCount
    positivity
  have hne : (activeChainPositionCount I w v : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt hc
  -- Cancellation uses the positive interval length, chain count and position count.
  rw [selectedSource_mass_eq_inverse_mul_remainder P enc K I
    hv hw hnonmax A,
    ENNReal.mul_inv_cancel_left hne (ENNReal.natCast_ne_top _)]

private theorem nativeBoolMass_ne_top (program : ProbComp Bool) :
    𝒟[program] {true} ≠ ∞ :=
  ne_top_of_le_ne_top (by simp : (1 : ℝ≥0∞) ≠ ∞) (evalDist_apply_le_one program {true})

private theorem native_telescope_toReal
    (source ideal terminal real : ProbComp Bool) (n : ℕ)
    (ht : 𝒟[source] {true} + (n : ℝ≥0∞) * 𝒟[ideal] {true} =
      𝒟[terminal] {true} + (n : ℝ≥0∞) * 𝒟[real] {true}) :
    (𝒟[source] {true}).toReal = (𝒟[terminal] {true}).toReal +
      (n : ℝ) * ((𝒟[real] {true}).toReal - (𝒟[ideal] {true}).toReal) := by
  have hprod (p : ProbComp Bool) : (n : ℝ≥0∞) * 𝒟[p] {true} ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) (nativeBoolMass_ne_top p)
  have h := congrArg ENNReal.toReal ht
  rw [ENNReal.toReal_add (nativeBoolMass_ne_top source) (hprod ideal),
    ENNReal.toReal_add (nativeBoolMass_ne_top terminal) (hprod real)] at h
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h
  linarith

private theorem activeRemainderMass_eq_signed_terminal
    [SampleableType H] [SampleableType R] [DecidableEq T]
    [DecidableEq H] [DecidableEq M] [DecidableEq R]
    [DecidableEq (GXMSS.Signature R H h v)]
    (P : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K : ℕ)
    (I : NonemptyInterval (Fin (2 ^ h)))
    (hv : 0 < v) (hw : 0 < w)
    (hnonmax : enc.NoMaximumOutput)
    (A : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v)) :
    let c : ℝ := activeChainPositionCount I w v
    (𝒟[activeRemainderExperiment P enc K I A] {true}).toReal =
      c * (𝒟[selectedPreimageExperiment P enc K I hv hw A] {true}).toReal +
        c * (2 ^ w - 1 : ℕ) *
          ((𝒟[SM_DT_UD_Experiment .real
            (chainUndetectabilityReduction P enc K I hv hw A)] {true}).toReal -
          (𝒟[SM_DT_UD_Experiment .ideal
            (chainUndetectabilityReduction P enc K I hv hw A)] {true}).toReal) := by
  have ht := native_telescope_toReal _ _ _ _ _
    (selectedSource_native_telescope P enc K I hv hw A)
  rw [activeRemainderMass_eq_selectorCount_mul_selectedSourceMass P enc K I hv hw hnonmax A,
    ENNReal.toReal_mul, ENNReal.toReal_natCast, ht]
  push_cast
  ring

/-- The active matching branch is bounded by its three actual original collision reductions,
the original-domain chain PRE advantage and the signed real-minus-ideal chain UD contribution.
The query bound counts every signing request, including failures, inactive requests and repeats. -/
theorem activeMatchingMass_le_signed_advantages
    [SampleableType H] [SampleableType R]
    [DecidableEq T] [DecidableEq X] [DecidableEq H] [DecidableEq M] [DecidableEq R]
    [DecidableEq (GXMSS.Signature R H h v)]
    (P : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K qs : ℕ)
    (I : NonemptyInterval (Fin (2 ^ h)))
    (hv : 0 < v) (hw : 0 < w)
    (hnonmax : enc.NoMaximumOutput)
    (A : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v)) (hqueries : SigningQueryBound qs A) :
    let c : ℝ := activeChainPositionCount I w v
    (Pr{let p ← (intervalScheme P enc K I).interactionWithSecretKey A}[
        activeMatchingEvent P enc K I p.1 p.2 = true]).toReal ≤
      (TargetCollisionResistance.advantage
        (GXMSS.Interval.Reductions.encodingTargetCollisionReduction P enc qs K I A)).toReal +
      (SM_DT_TCR_Advantage
        (GXMSS.Interval.Reductions.Chain.sameMessageRandomizerChainTargetCollisionReduction
          P enc K I A)).toReal +
      (SM_DT_TCR_Advantage
        (GXMSS.Interval.Reductions.Chain.chainCutTargetCollisionReduction P enc K I A)).toReal +
      c * (SM_DT_PRE_Advantage (selectedChainPreimageReduction P enc K I hv hw A)).toReal +
      c * (2 ^ w - 1 : ℕ) *
        ((𝒟[SM_DT_UD_Experiment .real
          (chainUndetectabilityReduction P enc K I hv hw A)] {true}).toReal -
        (𝒟[SM_DT_UD_Experiment .ideal
          (chainUndetectabilityReduction P enc K I hv hw A)] {true}).toReal) := by
  have hp := activeMatchingMass_le_collision_masses_add_remainder P enc K I A
  change Pr{let p ← (intervalScheme P enc K I).interactionWithSecretKey A}[
        activeMatchingEvent P enc K I p.1 p.2 = true] ≤
    𝒟[encodingCollisionExperiment P enc K I A] {true} +
    𝒟[sameMessageRandomizerChainCollisionExperiment P enc K I A] {true} +
    𝒟[chainCutCollisionExperiment P enc K I A] {true} +
    𝒟[activeRemainderExperiment P enc K I A] {true} at hp
  have hpReal := ENNReal.toReal_mono
    (add_ne_top.mpr ⟨add_ne_top.mpr ⟨add_ne_top.mpr
      ⟨nativeBoolMass_ne_top _, nativeBoolMass_ne_top _⟩, nativeBoolMass_ne_top _⟩,
      nativeBoolMass_ne_top _⟩) hp
  rw [ENNReal.toReal_add (by finiteness) (nativeBoolMass_ne_top _),
    ENNReal.toReal_add (by finiteness) (nativeBoolMass_ne_top _),
    ENNReal.toReal_add (nativeBoolMass_ne_top _) (nativeBoolMass_ne_top _),
    activeRemainderMass_eq_signed_terminal P enc K I hv hw hnonmax A] at hpReal
  have he := ENNReal.toReal_mono (nativeBoolMass_ne_top _)
    (encodingCollisionMass_le_advantage P enc qs K I A hqueries)
  have hf := ENNReal.toReal_mono (nativeBoolMass_ne_top _)
    (sameMessageRandomizerChainCollisionMass_le_advantage P enc K I A)
  have hs := ENNReal.toReal_mono (nativeBoolMass_ne_top _)
    (chainCutCollisionMass_le_advantage P enc K I A)
  have hpre := ENNReal.toReal_mono (nativeBoolMass_ne_top _)
    (selectedPreimageMass_le_advantage P enc K I hv hw A)
  have hc : (0 : ℝ) ≤ (activeChainPositionCount I w v : ℝ) := by positivity
  rw [← add_assoc] at hpReal
  exact hpReal.trans (add_le_add (add_le_add (add_le_add (add_le_add he hf) hs)
    (mul_le_mul_of_nonneg_left hpre hc)) le_rfl)

private theorem selectedSourceMass_le_terminal_add_ud
    [SampleableType H] [SampleableType R] [DecidableEq T]
    [DecidableEq H] [DecidableEq M] [DecidableEq R]
    [DecidableEq (GXMSS.Signature R H h v)]
    (P : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K : ℕ)
    (I : NonemptyInterval (Fin (2 ^ h)))
    (hv : 0 < v) (hw : 0 < w)
    (A : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v)) :
    𝒟[selectedSourceExperiment P enc K I hv hw A] {true} ≤
      𝒟[selectedPreimageExperiment P enc K I hv hw A] {true} +
        ((2 ^ w - 1 : ℕ) : ℝ≥0∞) *
          SM_DT_UD_Advantage (chainUndetectabilityReduction P enc K I hv hw A) := by
  have hdist := MeasureTheory.Measure.apply_true_le_add_boolDist
    𝒟[SM_DT_UD_Experiment .real (chainUndetectabilityReduction P enc K I hv hw A)]
    𝒟[SM_DT_UD_Experiment .ideal (chainUndetectabilityReduction P enc K I hv hw A)]
  have hfinite := ENNReal.mul_ne_top (ENNReal.natCast_ne_top (2 ^ w - 1))
    (nativeBoolMass_ne_top
      (SM_DT_UD_Experiment .ideal (chainUndetectabilityReduction P enc K I hv hw A)))
  apply ENNReal.le_of_add_le_add_right hfinite
  calc
    _ = 𝒟[selectedPreimageExperiment P enc K I hv hw A] {true} +
        ((2 ^ w - 1 : ℕ) : ℝ≥0∞) *
          𝒟[SM_DT_UD_Experiment .real
            (chainUndetectabilityReduction P enc K I hv hw A)] {true} :=
      selectedSource_native_telescope P enc K I hv hw A
    _ ≤ 𝒟[selectedPreimageExperiment P enc K I hv hw A] {true} +
        ((2 ^ w - 1 : ℕ) : ℝ≥0∞) *
          (𝒟[SM_DT_UD_Experiment .ideal
            (chainUndetectabilityReduction P enc K I hv hw A)] {true} +
            SM_DT_UD_Advantage (chainUndetectabilityReduction P enc K I hv hw A)) := by
      gcongr
      exact hdist
    _ = _ := by rw [mul_add]; ac_rfl

/-- The two chain collision events share one native target-collision charge. -/
theorem activeMatchingMass_le_combinedChain_advantages
    [SampleableType H] [SampleableType R]
    [DecidableEq T] [DecidableEq X] [DecidableEq H] [DecidableEq M] [DecidableEq R]
    [DecidableEq (GXMSS.Signature R H h v)]
    (P : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K qs : ℕ)
    (I : NonemptyInterval (Fin (2 ^ h)))
    (hv : 0 < v) (hw : 0 < w)
    (hnonmax : enc.NoMaximumOutput)
    (A : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v)) (hqueries : SigningQueryBound qs A) :
    let c : ℝ≥0∞ := activeChainPositionCount I w v
    Pr{let p ← (intervalScheme P enc K I).interactionWithSecretKey A}[
        activeMatchingEvent P enc K I p.1 p.2 = true] ≤
      TargetCollisionResistance.advantage
        (GXMSS.Interval.Reductions.encodingTargetCollisionReduction P enc qs K I A) +
      SM_DT_TCR_Advantage (combinedChainTargetCollisionReduction P enc K I A) +
      c * SM_DT_PRE_Advantage (chainPreimageReduction P enc K I hv hw A) +
      c * ((2 ^ w - 1 : ℕ) : ℝ≥0∞) *
        SM_DT_UD_Advantage (chainUndetectabilityReduction P enc K I hv hw A) := by
  have hrem := activeRemainderMass_eq_selectorCount_mul_selectedSourceMass P enc K I hv hw hnonmax A
  have hterminal := selectedSourceMass_le_terminal_add_ud P enc K I hv hw A
  have hpre := selectedPreimageMass_le_fixedFallbackAdvantage P enc K I hv hw A
  have hchain : 𝒟[activeRemainderExperiment P enc K I A] {true} ≤
      (activeChainPositionCount I w v : ℝ≥0∞) *
        (SM_DT_PRE_Advantage (chainPreimageReduction P enc K I hv hw A) +
        ((2 ^ w - 1 : ℕ) : ℝ≥0∞) *
          SM_DT_UD_Advantage (chainUndetectabilityReduction P enc K I hv hw A)) := by
    rw [hrem]
    gcongr
    exact hterminal.trans (add_le_add hpre le_rfl)
  calc
    _ ≤ 𝒟[encodingCollisionExperiment P enc K I A] {true} +
        SM_DT_TCR_Advantage (combinedChainTargetCollisionReduction P enc K I A) +
        𝒟[activeRemainderExperiment P enc K I A] {true} :=
      activeMatchingMass_le_encoding_add_chainCollision_add_remainder P enc K I A
    _ ≤ _ := by
      have htotal := add_le_add (add_le_add
        (encodingCollisionMass_le_advantage P enc qs K I A hqueries)
        (le_refl (SM_DT_TCR_Advantage (combinedChainTargetCollisionReduction P enc K I A)))) hchain
      simpa only [ProbCompRuntime.probComp_evalDist, mul_add, mul_assoc, add_assoc] using htotal

/-- The native active matching mass is bounded by the three actual original collision
advantages and the original-domain chain UD/PRE advantages, with exact active selector coefficients.
The absolute Boolean distance is taken after the signed native telescope. -/
theorem activeMatchingMass_le_advantages
    [SampleableType H] [SampleableType R]
    [DecidableEq T] [DecidableEq X] [DecidableEq H] [DecidableEq M] [DecidableEq R]
    [DecidableEq (GXMSS.Signature R H h v)]
    (P : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K qs : ℕ)
    (I : NonemptyInterval (Fin (2 ^ h)))
    (hv : 0 < v) (hw : 0 < w)
    (hnonmax : enc.NoMaximumOutput)
    (A : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v)) (hqueries : SigningQueryBound qs A) :
    let c : ℝ≥0∞ := activeChainPositionCount I w v
    Pr{let p ← (intervalScheme P enc K I).interactionWithSecretKey A}[
        activeMatchingEvent P enc K I p.1 p.2 = true] ≤
      TargetCollisionResistance.advantage
        (GXMSS.Interval.Reductions.encodingTargetCollisionReduction P enc qs K I A) +
      SM_DT_TCR_Advantage
        (GXMSS.Interval.Reductions.Chain.sameMessageRandomizerChainTargetCollisionReduction P enc K
            I A) +
      SM_DT_TCR_Advantage
        (GXMSS.Interval.Reductions.Chain.chainCutTargetCollisionReduction P enc K I A) +
      c * SM_DT_PRE_Advantage (selectedChainPreimageReduction P enc K I hv hw A) +
      c * ((2 ^ w - 1 : ℕ) : ℝ≥0∞) *
        SM_DT_UD_Advantage (chainUndetectabilityReduction P enc K I hv hw A) := by
  have hrem := activeRemainderMass_eq_selectorCount_mul_selectedSourceMass P enc K I hv hw hnonmax A
  have hterminal := selectedSourceMass_le_terminal_add_ud P enc K I hv hw A
  have hpre := selectedPreimageMass_le_advantage P enc K I hv hw A
  have hchain : 𝒟[activeRemainderExperiment P enc K I A] {true} ≤
      (activeChainPositionCount I w v : ℝ≥0∞) *
        (SM_DT_PRE_Advantage (selectedChainPreimageReduction P enc K I hv hw A) +
        ((2 ^ w - 1 : ℕ) : ℝ≥0∞) *
          SM_DT_UD_Advantage (chainUndetectabilityReduction P enc K I hv hw A)) := by
    rw [hrem]
    gcongr
    exact hterminal.trans (add_le_add hpre le_rfl)
  calc
    _ ≤ 𝒟[encodingCollisionExperiment P enc K I A] {true} +
        𝒟[sameMessageRandomizerChainCollisionExperiment P enc K I A] {true} +
        𝒟[chainCutCollisionExperiment P enc K I A] {true} +
        𝒟[activeRemainderExperiment P enc K I A] {true} :=
      activeMatchingMass_le_collision_masses_add_remainder P enc K I A
    _ ≤ _ := by
      have htotal := add_le_add (add_le_add (add_le_add
        (encodingCollisionMass_le_advantage P enc qs K I A hqueries)
        (sameMessageRandomizerChainCollisionMass_le_advantage P enc K I A))
        (chainCutCollisionMass_le_advantage P enc K I A)) hchain
      simpa only [ProbCompRuntime.probComp_evalDist, mul_add, mul_assoc, add_assoc] using htotal

/-- The active matching branch is bounded by its three actual original collision reductions,
the actual fixed-fallback chain PRE advantage and the signed real-minus-ideal chain UD contribution.
The query bound counts every signing request, including failures, inactive requests and repeats. -/
theorem activeMatchingMass_le_signed_fixedFallback_advantages
    [SampleableType H] [SampleableType R]
    [DecidableEq T] [DecidableEq X] [DecidableEq H] [DecidableEq M] [DecidableEq R]
    [DecidableEq (GXMSS.Signature R H h v)]
    (P : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K qs : ℕ)
    (I : NonemptyInterval (Fin (2 ^ h)))
    (hv : 0 < v) (hw : 0 < w)
    (hnonmax : enc.NoMaximumOutput)
    (A : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v)) (hqueries : SigningQueryBound qs A) :
    let c : ℝ := activeChainPositionCount I w v
    (Pr{let p ← (intervalScheme P enc K I).interactionWithSecretKey A}[
        activeMatchingEvent P enc K I p.1 p.2 = true]).toReal ≤
      (TargetCollisionResistance.advantage
        (GXMSS.Interval.Reductions.encodingTargetCollisionReduction P enc qs K I A)).toReal +
      (SM_DT_TCR_Advantage
        (GXMSS.Interval.Reductions.Chain.sameMessageRandomizerChainTargetCollisionReduction
          P enc K I A)).toReal +
      (SM_DT_TCR_Advantage
        (GXMSS.Interval.Reductions.Chain.chainCutTargetCollisionReduction P enc K I A)).toReal +
      c * (SM_DT_PRE_Advantage (chainPreimageReduction P enc K I hv hw A)).toReal +
      c * (2 ^ w - 1 : ℕ) *
        ((𝒟[SM_DT_UD_Experiment .real
          (chainUndetectabilityReduction P enc K I hv hw A)] {true}).toReal -
        (𝒟[SM_DT_UD_Experiment .ideal
          (chainUndetectabilityReduction P enc K I hv hw A)] {true}).toReal) := by
  have hp := activeMatchingMass_le_collision_masses_add_remainder P enc K I A
  change Pr{let p ← (intervalScheme P enc K I).interactionWithSecretKey A}[
        activeMatchingEvent P enc K I p.1 p.2 = true] ≤
    𝒟[encodingCollisionExperiment P enc K I A] {true} +
    𝒟[sameMessageRandomizerChainCollisionExperiment P enc K I A] {true} +
    𝒟[chainCutCollisionExperiment P enc K I A] {true} +
    𝒟[activeRemainderExperiment P enc K I A] {true} at hp
  have hpReal := ENNReal.toReal_mono
    (add_ne_top.mpr ⟨add_ne_top.mpr ⟨add_ne_top.mpr
      ⟨nativeBoolMass_ne_top _, nativeBoolMass_ne_top _⟩, nativeBoolMass_ne_top _⟩,
      nativeBoolMass_ne_top _⟩) hp
  rw [ENNReal.toReal_add (by finiteness) (nativeBoolMass_ne_top _),
    ENNReal.toReal_add (by finiteness) (nativeBoolMass_ne_top _),
    ENNReal.toReal_add (nativeBoolMass_ne_top _) (nativeBoolMass_ne_top _),
    activeRemainderMass_eq_signed_terminal P enc K I hv hw hnonmax A] at hpReal
  have he := ENNReal.toReal_mono (nativeBoolMass_ne_top _)
    (encodingCollisionMass_le_advantage P enc qs K I A hqueries)
  have hf := ENNReal.toReal_mono (nativeBoolMass_ne_top _)
    (sameMessageRandomizerChainCollisionMass_le_advantage P enc K I A)
  have hs := ENNReal.toReal_mono (nativeBoolMass_ne_top _)
    (chainCutCollisionMass_le_advantage P enc K I A)
  have hpre := ENNReal.toReal_mono (nativeBoolMass_ne_top _)
    (selectedPreimageMass_le_fixedFallbackAdvantage P enc K I hv hw A)
  have hc : (0 : ℝ) ≤ (activeChainPositionCount I w v : ℝ) := by positivity
  rw [← add_assoc] at hpReal
  exact hpReal.trans (add_le_add (add_le_add (add_le_add (add_le_add he hf) hs)
    (mul_le_mul_of_nonneg_left hpre hc)) le_rfl)

/-- The native active matching mass is bounded by the three actual original collision
advantages and the original-domain chain UD/PRE advantages, with exact active selector coefficients.
The absolute Boolean distance is taken after the signed native telescope. -/
theorem activeMatchingMass_le_fixedFallback_advantages
    [SampleableType H] [SampleableType R]
    [DecidableEq T] [DecidableEq X] [DecidableEq H] [DecidableEq M] [DecidableEq R]
    [DecidableEq (GXMSS.Signature R H h v)]
    (P : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K qs : ℕ)
    (I : NonemptyInterval (Fin (2 ^ h)))
    (hv : 0 < v) (hw : 0 < w)
    (hnonmax : enc.NoMaximumOutput)
    (A : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v)) (hqueries : SigningQueryBound qs A) :
    let c : ℝ≥0∞ := activeChainPositionCount I w v
    Pr{let p ← (intervalScheme P enc K I).interactionWithSecretKey A}[
        activeMatchingEvent P enc K I p.1 p.2 = true] ≤
      TargetCollisionResistance.advantage
        (GXMSS.Interval.Reductions.encodingTargetCollisionReduction P enc qs K I A) +
      SM_DT_TCR_Advantage
        (GXMSS.Interval.Reductions.Chain.sameMessageRandomizerChainTargetCollisionReduction P enc K
            I A) +
      SM_DT_TCR_Advantage
        (GXMSS.Interval.Reductions.Chain.chainCutTargetCollisionReduction P enc K I A) +
      c * SM_DT_PRE_Advantage (chainPreimageReduction P enc K I hv hw A) +
      c * ((2 ^ w - 1 : ℕ) : ℝ≥0∞) *
        SM_DT_UD_Advantage (chainUndetectabilityReduction P enc K I hv hw A) := by
  have hb := activeMatchingMass_le_combinedChain_advantages P enc K qs I hv hw hnonmax A hqueries
  dsimp only at hb ⊢
  apply hb.trans
  rw [add_assoc _
    (SM_DT_TCR_Advantage (sameMessageRandomizerChainTargetCollisionReduction P enc K I A))
    (SM_DT_TCR_Advantage (chainCutTargetCollisionReduction P enc K I A))]
  gcongr
  exact combinedChainTargetCollisionAdvantage_le_add P enc K I A

/-- Two distinct global codewords supply positivity and nonmaximum outputs for the native bound. -/
theorem activeMatchingMass_le_advantages_of_two_codewords
    [SampleableType H] [SampleableType R]
    [DecidableEq T] [DecidableEq X] [DecidableEq H] [DecidableEq M] [DecidableEq R]
    [DecidableEq (GXMSS.Signature R H h v)]
    (P : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K qs : ℕ)
    (I : NonemptyInterval (Fin (2 ^ h)))
    (htwo : ∃ x y : Codeword v (2 ^ w), x ∈ enc.code ∧ y ∈ enc.code ∧ x ≠ y)
    (A : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v)) (hqueries : SigningQueryBound qs A) :
    let hv : 0 < v := by
      have := enc.two_le_length_of_two_codewords htwo
      omega
    let hw : 0 < w := by
      by_contra hz
      have hw0 : w = 0 := by omega
      have hr := enc.two_le_radix_of_two_codewords htwo
      simp [hw0] at hr
    let c : ℝ≥0∞ := activeChainPositionCount I w v
    Pr{let p ← (intervalScheme P enc K I).interactionWithSecretKey A}[
        activeMatchingEvent P enc K I p.1 p.2 = true] ≤
      TargetCollisionResistance.advantage
        (GXMSS.Interval.Reductions.encodingTargetCollisionReduction P enc qs K I A) +
      SM_DT_TCR_Advantage
        (GXMSS.Interval.Reductions.Chain.sameMessageRandomizerChainTargetCollisionReduction P enc K
            I A) +
      SM_DT_TCR_Advantage
        (GXMSS.Interval.Reductions.Chain.chainCutTargetCollisionReduction P enc K I A) +
      c * SM_DT_PRE_Advantage (selectedChainPreimageReduction P enc K I hv hw A) +
      c * ((2 ^ w - 1 : ℕ) : ℝ≥0∞) *
        SM_DT_UD_Advantage (chainUndetectabilityReduction P enc K I hv hw A) := by
  have hv : 0 < v := by
    have := enc.two_le_length_of_two_codewords htwo
    omega
  have hw : 0 < w := by
    by_contra hz
    have hw0 : w = 0 := by omega
    have hr := enc.two_le_radix_of_two_codewords htwo
    simp [hw0] at hr
  exact activeMatchingMass_le_advantages P enc K qs I hv hw
    (enc.noMaximumOutput_of_two_codewords htwo) A hqueries

/-- Two distinct global codewords supply positivity and nonmaximum outputs for the native bound. -/
theorem activeMatchingMass_le_fixedFallback_advantages_of_two_codewords
    [SampleableType H] [SampleableType R]
    [DecidableEq T] [DecidableEq X] [DecidableEq H] [DecidableEq M] [DecidableEq R]
    [DecidableEq (GXMSS.Signature R H h v)]
    (P : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K qs : ℕ)
    (I : NonemptyInterval (Fin (2 ^ h)))
    (htwo : ∃ x y : Codeword v (2 ^ w), x ∈ enc.code ∧ y ∈ enc.code ∧ x ≠ y)
    (A : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v)) (hqueries : SigningQueryBound qs A) :
    let hv : 0 < v := by
      have := enc.two_le_length_of_two_codewords htwo
      omega
    let hw : 0 < w := by
      by_contra hz
      have hw0 : w = 0 := by omega
      have hr := enc.two_le_radix_of_two_codewords htwo
      simp [hw0] at hr
    let c : ℝ≥0∞ := activeChainPositionCount I w v
    Pr{let p ← (intervalScheme P enc K I).interactionWithSecretKey A}[
        activeMatchingEvent P enc K I p.1 p.2 = true] ≤
      TargetCollisionResistance.advantage
        (GXMSS.Interval.Reductions.encodingTargetCollisionReduction P enc qs K I A) +
      SM_DT_TCR_Advantage
        (GXMSS.Interval.Reductions.Chain.sameMessageRandomizerChainTargetCollisionReduction P enc K
            I A) +
      SM_DT_TCR_Advantage
        (GXMSS.Interval.Reductions.Chain.chainCutTargetCollisionReduction P enc K I A) +
      c * SM_DT_PRE_Advantage (chainPreimageReduction P enc K I hv hw A) +
      c * ((2 ^ w - 1 : ℕ) : ℝ≥0∞) *
        SM_DT_UD_Advantage (chainUndetectabilityReduction P enc K I hv hw A) := by
  have hv : 0 < v := by
    have := enc.two_le_length_of_two_codewords htwo
    omega
  have hw : 0 < w := by
    by_contra hz
    have hw0 : w = 0 := by omega
    have hr := enc.two_le_radix_of_two_codewords htwo
    simp [hw0] at hr
  exact activeMatchingMass_le_fixedFallback_advantages P enc K qs I hv hw
    (enc.noMaximumOutput_of_two_codewords htwo) A hqueries

end GXMSS.Interval.Unforgeability
