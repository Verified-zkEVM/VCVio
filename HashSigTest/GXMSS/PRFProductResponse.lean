/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import HashSig.GXMSS.Security.Interval.PRFDerivedUnforgeability
public import HashSig.GXMSS.Security.Interval.PRFDerivedFullRange
import VCVio.CryptoFoundations.MerkleTree.Addressed.NatIndexed.Climb

/-!
# Product responses and actual PRF key sampling

Finite product responses supply the projection laws. A nonuniform captured Boolean key sampler
gives the complete signing reduction PRF advantage one sixth. The full-range theorem also
applies to an interpretation with a biased filler.
-/

public section

namespace GXMSS.PRFProductResponseTest

open IncomparableEncoding IntervalMerkle OracleComp OracleSpec ENNReal

/-- Product response for one seed, one chain start, one retry and one filler projection. -/
abbrev Response := Unit × Bool × Bool × Bool

/-- Uniform pairs have the canonical first-coordinate marginal. -/
private theorem product_fst (A B : Type) [SampleableType A] [SampleableType B] :
    (Prod.fst <$> ($ᵗ (A × B))) =ᵈ ($ᵗ A) := by
  apply evalDistEq_iff_evalDist_eq.mpr
  let : MeasurableSpace A := ⊤
  simpa using SampleableType.evalDist_uniformSample_prod_bind_fst
    (β := B) (pure : A → ProbComp A)

/-- Uniform pairs have the canonical second-coordinate marginal. -/
private theorem product_snd (A B : Type) [SampleableType A] [SampleableType B] :
    (Prod.snd <$> ($ᵗ (A × B))) =ᵈ ($ᵗ B) := by
  apply evalDistEq_iff_evalDist_eq.mpr
  let : MeasurableSpace B := ⊤
  rw [SampleableType.uniformSample_prod_eq_bind]
  simp [map_bind]

/-- The interval interpretation extends its complete-tree projections. -/
@[expose] def projection : Interval.PRFDerived.Interpretation Unit Bool Bool Response where
  publicParameter := Prod.fst
  chainStart := fun response => response.2.1
  retryRandomizer := fun response => response.2.2.1
  fillerDigest := fun response => response.2.2.2

private theorem start_marginal :
    (projection.chainStart <$> ($ᵗ Response)) =ᵈ ($ᵗ Bool) := by
  calc
    _ =ᵈ (Prod.fst <$> ($ᵗ (Bool × Bool × Bool))) := by
      simpa only [Functor.map_map, Function.comp_def, projection] using
        (product_snd Unit (Bool × Bool × Bool)).map Prod.fst
    _ =ᵈ ($ᵗ Bool) := product_fst Bool (Bool × Bool)

private theorem retry_marginal :
    (projection.retryRandomizer <$> ($ᵗ Response)) =ᵈ ($ᵗ Bool) := by
  calc
    _ =ᵈ ((fun response : Bool × Bool × Bool => response.2.1) <$>
        ($ᵗ (Bool × Bool × Bool))) := by
      simpa only [Functor.map_map, Function.comp_def, projection] using
        (product_snd Unit (Bool × Bool × Bool)).map (fun response => response.2.1)
    _ =ᵈ (Prod.fst <$> ($ᵗ (Bool × Bool))) := by
      simpa only [Functor.map_map, Function.comp_def] using
        (product_snd Bool (Bool × Bool)).map Prod.fst
    _ =ᵈ ($ᵗ Bool) := product_fst Bool Bool

private theorem filler_marginal :
    (projection.fillerDigest <$> ($ᵗ Response)) =ᵈ ($ᵗ Bool) := by
  calc
    _ =ᵈ ((fun response : Bool × Bool × Bool => response.2.2) <$>
        ($ᵗ (Bool × Bool × Bool))) := by
      simpa only [Functor.map_map, Function.comp_def, projection] using
        (product_snd Unit (Bool × Bool × Bool)).map (fun response => response.2.2)
    _ =ᵈ (Prod.snd <$> ($ᵗ (Bool × Bool))) := by
      simpa only [Functor.map_map, Function.comp_def] using
        (product_snd Bool (Bool × Bool)).map Prod.snd
    _ =ᵈ ($ᵗ Bool) := product_snd Bool Bool

/-- A finite hash interface with a lossless unit public seed. -/
@[expose] def hash : HashInstance Unit ((Fin 8 × Fin 2 × Fin 1) ⊕ (Fin 4 × Fin 8))
    (Bool ⊕ ((Bool × Bool) ⊕ (Fin 2 → Bool))) Bool 3 1 2 where
  thf := ⟨pure (), fun _ _ input => match input with | .inl x => !x | .inr _ => false⟩
  digestInput := ⟨Sum.inl, Sum.inl_injective⟩
  pairInput := ⟨fun pair => Sum.inr (Sum.inl pair),
    Function.Injective.comp Sum.inr_injective Sum.inl_injective⟩
  vectorInput := ⟨fun vector => Sum.inr (Sum.inr vector),
    Function.Injective.comp Sum.inr_injective Sum.inr_injective⟩
  chainTweak := ⟨Sum.inl, Sum.inl_injective⟩
  treeTweak := ⟨Sum.inr, Sum.inr_injective⟩
  chain_ne_tree := fun c t => Sum.inl_ne_inr (a := c) (b := t)

/-- All four projection laws are proved for the canonical product sampler. -/
theorem projection_laws :
    Interval.PRFDerived.Unforgeability.PublicSeedSamplingLaw hash projection ∧
    Interval.PRFDerived.Unforgeability.ChainStartSamplingLaw projection ∧
    Interval.PRFDerived.Unforgeability.RetrySamplingLaw projection ∧
    Interval.PRFDerived.Unforgeability.FillerSamplingLaw projection := by
  refine ⟨?_, start_marginal, retry_marginal, filler_marginal⟩
  refine EvalDistEq.trans (product_fst Unit (Bool × Bool × Bool)) ?_
  change ($ᵗ Unit : ProbComp Unit) =ᵈ (pure () : ProbComp Unit)
  apply evalDistEq_iff_evalDist_eq.mpr
  apply MeasureTheory.Measure.ext_of_singleton
  intro x
  cases x
  simp [SampleableType.evalDist_uniformSample_singleton]

/-- The two length-two binary words of digit sum one form the entire code. -/
@[expose] def enc : IncomparableEncoding Unit Unit Bool (Fin 8) 2 2 where
  code := {word | word = ![0, 1] ∨ word = ![1, 0]}
  incomparable := by
    intro x hx y hy hne
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      exact incomparableWords_of_sum_eq hne (by decide)
  encode := fun _ _ r _ => some (if r then ![0, 1] else ![1, 0])
  mem_code_of_encode_eq_some := by
    intro _ _ r _ word hw
    cases r <;> simp_all [eq_comm]

/-- The explicit two-word code is exactly the length-two binary fixed-sum code. -/
theorem code_iff_sum (word : Codeword 2 2) :
    word ∈ enc.code ↔ ∑ i, (word i).val = 1 := by
  change (word = ![0, 1] ∨ word = ![1, 0]) ↔ _
  have hword : word = ![word 0, word 1] := by
    funext index
    fin_cases index <;> rfl
  rw [hword]
  generalize word 0 = first, word 1 = second
  fin_cases first <;> fin_cases second <;> decide

private theorem two_codewords : ∃ x y : Codeword 2 2,
    x ∈ enc.code ∧ y ∈ enc.code ∧ x ≠ y := by
  exact ⟨![0, 1], ![1, 0], by simp [enc],
    by simp [enc], by decide⟩

/-- The actual captured key sampler gives true mass one third. -/
@[expose] def prf :
    PRFScheme Bool (Interval.PRFDerived.Query Unit Unit 3 2) Response where
  keygen := (fun i : Fin 3 => decide (i = 0)) <$> ($ᵗ Fin 3)
  eval key _ := ((), key, key, key)

/-- Request a signature and set its randomizer to false. After a successful reply, the pair is fresh
exactly when the returned randomizer was true. -/
@[expose] def adversary : SyncSignatureAlg.UnforgeableAdversary unifSpec
    (PublicKey Unit Bool) (Fin 8) Unit (Signature Bool Bool 3 2) where
  forge _ := do
    let answer ← (unifSpec + SyncSignatureAlg.signingSpec (Fin 8) Unit
      (Signature Bool Bool 3 2)).query (.inr (3, ()))
    let sig := answer.getD ⟨false, fun _ => false, fun _ => false⟩
    return (3, (), {sig with randomizer := false})

private theorem one_signing_request :
    SyncSignatureAlg.SigningQueryBound 1 adversary := by
  intro pk
  dsimp [adversary, SyncSignatureAlg.Forgery]
  rw [isQueryBoundP_query_bind_iff]
  constructor
  · simp
  · intro answer
    exact isQueryBoundP_pure _ _ _

noncomputable section

/-- Decidable input equality for the native interval game. -/
local instance intervalQueryDecidableEq :
    DecidableEq (Interval.PRFDerived.Query Unit Unit 3 2) := Classical.decEq _
/-- Decidable input equality for the native complete game. -/
local instance completeQueryDecidableEq :
    DecidableEq (PRFDerived.Query Unit Unit 3 2) := Classical.decEq _

/-- The Boolean key draw has true mass one third, rather than the uniform one half. -/
theorem keygen_true_mass :
    let : MeasurableSpace Bool := ⊤
    𝒟[prf.keygen] {true} = (3 : ENNReal)⁻¹ := by
  let : MeasurableSpace Bool := ⊤
  let : MeasurableSpace (Fin 3) := ⊤
  change 𝒟[(fun i : Fin 3 => decide (i = 0)) <$> ($ᵗ Fin 3)] {true} = _
  rw [evalDist_map_of_discrete,
    MeasureTheory.Measure.map_apply Measurable.of_discrete (MeasurableSet.singleton true)]
  have hpre : (fun i : Fin 3 => decide (i = 0)) ⁻¹' {true} = {0} := by
    ext i
    simp
  rw [hpre, SampleableType.evalDist_uniformSample_singleton]
  norm_num

/-- This captured generator does not satisfy UniformKey. -/
theorem keygen_not_uniform : ¬ prf.UniformKey := by
  intro h
  let : MeasurableSpace Bool := ⊤
  have hmass := keygen_true_mass
  change 𝒟[prf.keygen] {true} = (3 : ENNReal)⁻¹ at hmass
  rw [h, SampleableType.evalDist_uniformSample_singleton] at hmass
  norm_num at hmass

private abbrev completePRF :=
  PRFScheme.DomainTransport.pullback prf Interval.PRFDerived.Query.complete

private def readStart :
    OracleComp (PRFScheme.PRFOracleSpec (PRFDerived.Query Unit Unit 3 2) Response) Bool :=
  projection.chainStart <$> PRFScheme.functionQuery (.start () 3 0)

/-- A real start query observes the biased key captured by the complete evaluator. -/
private theorem real_start_mass :
    let : MeasurableSpace Bool := ⊤
    𝒟[completePRF.prfRealExperiment readStart] {true} = (3 : ENNReal)⁻¹ := by
  have heq : completePRF.prfRealExperiment readStart = prf.keygen := by
    simp only [PRFScheme.prfRealExperiment, readStart, simulateQ_map,
      PRFScheme.simulateQ_prfRealQueryImpl_functionQuery, map_pure]
    change (prf.keygen >>= pure) = prf.keygen
    exact bind_pure _
  rw [heq]
  exact keygen_true_mass

/-- A fresh ideal start query observes the uniform start projection. -/
private theorem ideal_start_mass :
    let : MeasurableSpace Bool := ⊤
    𝒟[PRFScheme.prfIdealExperiment readStart] {true} = (2 : ENNReal)⁻¹ := by
  let : MeasurableSpace Bool := ⊤
  have heq : PRFScheme.prfIdealExperiment readStart = projection.chainStart <$> ($ᵗ Response) := by
    simp [PRFScheme.prfIdealExperiment, readStart, StateT.run'_eq, StateT.run_map,
      Functor.map_map]
  change 𝒟[PRFScheme.prfIdealExperiment readStart] {true} = _
  rw [heq, show 𝒟[projection.chainStart <$> ($ᵗ Response)] = 𝒟[$ᵗ Bool] from
      EvalDistEq.evalDist_eq projection_laws.2.1,
    SampleableType.evalDist_uniformSample_singleton]
  norm_num

private abbrev signer :=
  PRFDerived.scheme hash enc completePRF projection.toComplete 1

private def returnedRandomizer : ProbComp Bool := do
  let (_, secret) ← signer.keygen
  let answer ← signer.sign secret 3 ()
  return answer.any Signature.randomizer

private theorem signed_bit (key : Bool) :
    (fun sig : Option (Signature Bool Bool 3 2) => sig.any Signature.randomizer) <$>
      signer.sign key 3 () = pure key := by
  cases key <;> rfl

/-- The randomizer in a signature at epoch three retains the actual master-key law. -/
private theorem signed_randomizer_mass :
    let : MeasurableSpace Bool := ⊤
    𝒟[returnedRandomizer] {true} = (3 : ENNReal)⁻¹ := by
  have heq : returnedRandomizer = prf.keygen := by
    simp only [returnedRandomizer, signer, PRFDerived.scheme, bind_pure_comp]
    change (prf.keygen >>= fun key => _ <$> signer.sign key 3 ()) = prf.keygen
    simp only [signed_bit, bind_pure]
  rw [heq]
  exact keygen_true_mass

section
open SyncSignatureAlg

private abbrev Sig := Signature Bool Bool 3 2

private theorem accepts (sig : Sig) :
    GXMSS.verify hash enc ⟨false, ()⟩ (3 : Fin 8) () sig = true := by
  obtain ⟨r, ots, path⟩ := sig
  have last_node (leaf : Bool) :
      PerfectMerkleTree.climb (hash.nodeExtension ()) 3 leaf (List.ofFn path) = false := by
    rw [show List.ofFn path = [path 0, path 1] ++ [path 2] from rfl,
      PerfectMerkleTree.climb_concat]
    norm_num [HashInstance.nodeExtension, HashInstance.nodeHash, hash]
  cases r <;>
    change decide (PerfectMerkleTree.climb (hash.nodeExtension ()) 3 _ (List.ofFn path) = false)
      = true <;>
    exact decide_eq_true (last_node _)

private theorem strongValid_eq_randomizer (sig : Sig) :
    signer.strongValid (⟨false, ()⟩, (3, (), {sig with randomizer := false}),
      record (emptyHistory : History (Fin 8) Unit Sig) 3 () (some sig)) = sig.randomizer := by
  obtain ⟨r, ots, path⟩ := sig
  cases r <;> simp [strongValid, strongFresh, record, emptyHistory, Function.update,
    show signer.verify = GXMSS.verify hash enc from rfl, accepts]

private theorem fixed_real (key : Bool) :
    signer.strongValid <$> signer.interactionWithKeys adversary ⟨false, ()⟩ key = pure key := by
  let sig := (PRFDerived.run hash enc completePRF.eval projection.toComplete
    1 key 3 ()).output.getD ⟨false, fun _ => false, fun _ => false⟩
  have hsign : signer.sign key 3 () = pure (some sig) := by cases key <;> rfl
  have hbit : sig.randomizer = key := by cases key <;> rfl
  dsimp only [interactionWithKeys, runWithSigningOracle, runWithSigningKernel, adversary,
    Forgery, ExperimentResult]
  simp only [run_simulateQ_query_bind, simulateQ_pure, StateT.run_pure]
  dsimp only [StateT.run, StateT.bind, StateT.pure, signingKernelOracle, emptyHistory]
  simp only [OracleSpec.passthrough, QueryImpl.passthrough_add, QueryImpl.add_apply_inr,
    emptyHistory, hsign, pure_bind, Option.getD_some]
  exact congrArg (pure : Bool → ProbComp Bool) ((strongValid_eq_randomizer sig).trans hbit)

private theorem real_program :
    completePRF.prfRealExperiment (PRFDerived.Unforgeability.randgenPRFReduction
      hash enc projection.toComplete 1 adversary) = prf.keygen := by
  rw [PRFDerived.Unforgeability.randgenPRFReduction_real_strong, strongUnforgeableExperiment,
    interaction_eq_keygen_bind]
  change _ <$> ((prf.keygen >>= fun key => pure (PRFDerived.keys hash completePRF.eval
    projection.toComplete key)) >>= _) = _
  simp only [bind_assoc, pure_bind, map_bind]
  change (prf.keygen >>= fun key => signer.strongValid <$> signer.interactionWithKeys adversary
    ⟨false, ()⟩ key) = prf.keygen
  simp only [fixed_real, bind_pure]

private theorem real_mass :
    𝒟[completePRF.prfRealExperiment (PRFDerived.Unforgeability.randgenPRFReduction
      hash enc projection.toComplete 1 adversary)] {true} = (3 : ENNReal)⁻¹ := by
  rw [real_program]
  exact keygen_true_mass

private abbrev directSigner := GXMSS.scheme hash enc 1

private theorem direct_observation (starts : Fin 8 → Fin 2 → Bool) :
    directSigner.strongValid <$> directSigner.interactionWithKeys adversary
      (GXMSS.keys hash () starts).1 (GXMSS.keys hash () starts).2 = ($ᵗ Bool) := by
  rw [map_eq_bind_pure_comp]
  let observe : (PublicKey Unit Bool × (Fin 8 × Unit × Sig) × History (Fin 8) Unit Sig) →
      ProbComp Bool := fun x => pure (directSigner.strongValid x)
  change (directSigner.interactionWithKeys adversary (GXMSS.keys hash () starts).1
    (GXMSS.keys hash () starts).2 >>= observe) = _
  dsimp only [interactionWithKeys, runWithSigningOracle, runWithSigningKernel, adversary, Forgery,
    ExperimentResult]
  simp only [run_simulateQ_query_bind, simulateQ_pure, StateT.run_pure]
  dsimp only [StateT.run, StateT.bind, StateT.pure, signingKernelOracle,
    emptyHistory, directSigner, GXMSS.scheme]
  simp only [GXMSS.sign, IncomparableEncoding.retry_one, map_bind, bind_assoc,
    pure_bind, map_pure]
  simp only [OracleSpec.passthrough, QueryImpl.passthrough_add, QueryImpl.add_apply_inr,
    emptyHistory, pure_bind, bind_assoc]
  conv_rhs => rw [← bind_pure ($ᵗ Bool)]
  congr 1
  funext r
  cases r <;> dsimp only [observe] <;> apply congrArg pure <;> apply strongValid_eq_randomizer

private theorem ideal_mass :
    𝒟[PRFScheme.prfIdealExperiment (PRFDerived.Unforgeability.randgenPRFReduction
      hash enc projection.toComplete 1 adversary)] {true} = (2 : ENNReal)⁻¹ := by
  rw [PRFDerived.Unforgeability.ideal_adaptive_strong_correspondence hash enc projection.toComplete
    1 adversary projection_laws.1 projection_laws.2.1 projection_laws.2.2.1]
  have heq : directSigner.strongUnforgeableExperiment adversary =
      (sampleStarts Bool 3 2 >>= fun _ => $ᵗ Bool) := by
    rw [strongUnforgeableExperiment, interaction_eq_keygen_bind]
    change _ <$> ((sampleStarts Bool 3 2 >>= fun starts =>
      pure (GXMSS.keys hash () starts)) >>= _) = _
    simp only [bind_assoc, pure_bind, map_bind]
    exact congrArg (fun f => sampleStarts Bool 3 2 >>= f) (funext direct_observation)
  rw [heq, OracleComp.evalDist_bind_const, SampleableType.evalDist_uniformSample_singleton]
  norm_num

/-- The complete reduction observes true with masses one third and one half. -/
example :
    completePRF.prfAdvantage (PRFDerived.Unforgeability.randgenPRFReduction
      hash enc projection.toComplete 1 adversary) = (6 : ENNReal)⁻¹ := by
  rw [PRFScheme.prfAdvantage, MeasureTheory.Measure.boolDist, real_mass, ideal_mass]
  apply (ENNReal.toReal_eq_toReal_iff' (by unfold ENNReal.absDiff; finiteness) (by finiteness)).mp
  rw [ENNReal.absDiff_toReal (by simp) (by simp)]
  norm_num

end

/-- An intentionally biased filler leaves the complete projections unchanged. -/
@[expose] def badFillerProjection : Interval.PRFDerived.Interpretation Unit Bool Bool Response :=
  { projection with fillerDigest := fun _ => false }

/-- The fourth global projection premise is actually false. -/
theorem bad_filler_law :
    ¬ Interval.PRFDerived.Unforgeability.FillerSamplingLaw badFillerProjection := by
  intro h
  let : MeasurableSpace Bool := ⊤
  replace h : 𝒟[(fun _ : Response => false) <$> ($ᵗ Response)] = 𝒟[$ᵗ Bool] :=
    EvalDistEq.evalDist_eq h
  have htrue := congrArg (fun μ : MeasureTheory.Measure Bool => μ {true}) h
  norm_num at htrue
  have hn : (2 : ENNReal)⁻¹ ≠ 0 := by simp
  exact hn htrue.symm

/-- The interior interval still uses all four product projection laws. -/
theorem interval_security :
    let I : Interval 3 := ⟨3, 4, by decide⟩
    SyncSignatureAlg.strongUnforgeableAdvantage
      (Interval.PRFDerived.scheme hash enc prf projection 1 I)
      ProbCompRuntime.probComp adversary ≤
      Interval.PRFDerived.Unforgeability.strongUnforgeabilityBound hash enc prf projection 1 1 I
        (by decide) (by decide) adversary := by
  obtain ⟨hseed, hstart, hretry, hfiller⟩ := projection_laws
  exact Interval.PRFDerived.Unforgeability.strong_unforgeability_reduction_bound
    hash enc prf projection 1 1 ⟨3, 4, by decide⟩ (by decide) (by decide)
    (enc.noMaximumOutput_of_two_codewords two_codewords) adversary one_signing_request
    hseed hstart hretry hfiller

/-- A complete public endpoint applies with precisely the three complete projection laws. -/
theorem complete_security :
    let complete := PRFScheme.DomainTransport.pullback prf Interval.PRFDerived.Query.complete
    SyncSignatureAlg.strongUnforgeableAdvantage
      (PRFDerived.scheme hash enc complete projection.toComplete 1)
      ProbCompRuntime.probComp adversary ≤
      PRFDerived.Unforgeability.strongUnforgeabilityBound hash enc complete projection.toComplete
        1 1 (by decide) (by decide) adversary := by
  obtain ⟨hseed, hstart, hretry, _⟩ := projection_laws
  exact PRFDerived.Unforgeability.strong_unforgeability_reduction_bound hash enc
    (PRFScheme.DomainTransport.pullback prf Interval.PRFDerived.Query.complete)
    projection.toComplete 1 1 (by decide) (by decide)
    (enc.noMaximumOutput_of_two_codewords two_codewords) adversary one_signing_request
    hseed hstart hretry

/-- Full-range security applies even though its global filler premise is false. -/
theorem full_range_bad_filler_security :
    SyncSignatureAlg.strongUnforgeableAdvantage
      (Interval.PRFDerived.scheme hash enc prf badFillerProjection 1
        (Interval.full 3)) ProbCompRuntime.probComp adversary ≤
      Interval.PRFDerived.Unforgeability.fullRangeStrongUnforgeabilityBound hash enc prf
        badFillerProjection 1 1 (by decide) (by decide) adversary := by
  obtain ⟨hseed, hstart, hretry, _⟩ := projection_laws
  exact Interval.PRFDerived.Unforgeability.fullRangeStrongReductionBound hash enc prf
    badFillerProjection 1 1 (by decide) (by decide)
    (enc.noMaximumOutput_of_two_codewords two_codewords) adversary one_signing_request
    hseed hstart hretry

/-- The original-domain and full-range distinguishers each make at most eighteen function calls. -/
theorem full_range_query_bounds :
    IsQueryBoundP (Interval.PRFDerived.Unforgeability.prfReduction hash enc
      badFillerProjection 1 (Interval.full 3) adversary) (fun query => query.isRight = true) 18 ∧
    IsQueryBoundP (PRFDerived.Unforgeability.randgenPRFReduction hash enc
      projection.toComplete 1 adversary) (fun query => query.isRight = true) 18 := by
  constructor
  · simpa [Interval.PRFDerived.Unforgeability.functionQueryCount,
      Interval.PRFDerived.Unforgeability.keyMaterialQueryCount] using
      Interval.PRFDerived.Unforgeability.prfReduction_functionQuery_bound hash enc
        badFillerProjection 1 1 (Interval.full 3) adversary one_signing_request
  · exact PRFDerived.Unforgeability.randgenPRFReduction_functionQuery_bound hash enc
      projection.toComplete 1 1 adversary one_signing_request

end
end GXMSS.PRFProductResponseTest
