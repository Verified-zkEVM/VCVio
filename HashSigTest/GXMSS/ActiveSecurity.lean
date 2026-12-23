/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import HashSig.GXMSS.Security.Interval.Reductions.ActiveSecurity
import all HashSigTest.GXMSS.ChainCollision
import all HashSig.GXMSS.Security.Interval.Reductions.ChainPrograms
import all HashSig.GXMSS.Security.Interval.Reductions.SplicedView
import all HashSig.GXMSS.Chain
import all HashSig.GXMSS.Scheme
import all HashSig.GXMSS.Merkle
import HashSig.GXMSS.Interval.Merkle.Basic

/-!
# Singleton nonmaximum code and strong freshness controls

A one-coordinate singleton code satisfies the core nonmaximum premise and cannot have two
codewords. A constant hash admits two different valid signatures at the same message/randomizer
pair. The actual first signing record therefore permits a fresh strong forgery by flipping its OTS.
A six-way selector distinguishes a successful signing record from a failed one. On a three-epoch
interval the signed bound charges 42 preimage advantages and 294 real-minus-ideal UD differences.
-/

public section
namespace GXMSS.ActiveSecurityProbe
open ENNReal GXMSS.Reductions GXMSS.Interval.Reductions GXMSS.Interval.Reductions.Chain
open GXMSS.Interval.Unforgeability GXMSS.IntervalMerkle IncomparableEncoding
open OracleComp OracleSpec TweakableHash SyncSignatureAlg

/-- A one-step, one-chain hash instance with a constant output. -/
@[expose] def hash : HashInstance Unit ((Fin 1 × Fin 1 × Fin 1) ⊕ (Fin 1 × Fin 1))
    (Bool ⊕ ((Bool × Bool) ⊕ (Fin 1 → Bool))) Bool 0 1 1 where
  thf := ⟨pure (), fun _ _ _ => false⟩
  digestInput := ⟨Sum.inl, Sum.inl_injective⟩
  pairInput := ⟨fun pair => Sum.inr (Sum.inl pair),
    Function.Injective.comp Sum.inr_injective Sum.inl_injective⟩
  vectorInput := ⟨fun vector => Sum.inr (Sum.inr vector),
    Function.Injective.comp Sum.inr_injective Sum.inr_injective⟩
  chainTweak := ⟨Sum.inl, Sum.inl_injective⟩
  treeTweak := ⟨Sum.inr, Sum.inr_injective⟩
  chain_ne_tree := fun c t => Sum.inl_ne_inr (a := c) (b := t)

/-- The only emitted word is zero, which is below the maximum digit one. -/
@[expose] def encoding : IncomparableEncoding Unit Unit Unit (Fin 1) 1 2 where
  code := {fun _ => 0}
  incomparable := by
    intro x hx y hy hne
    exact (hne ((Set.mem_singleton_iff.mp hx).trans
      (Set.mem_singleton_iff.mp hy).symm)).elim
  encode := fun _ _ _ _ => some (fun _ => 0)
  mem_code_of_encode_eq_some := by
    intro _ _ _ _ word h
    simpa [eq_comm] using h

/-- The singleton global code satisfies the pointwise core premise. -/
theorem singleton_nonmaximum : encoding.NoMaximumOutput := by
  intro pp msg r ep word hword
  have hmem := encoding.mem_code_of_encode_eq_some hword
  have heq : word = (fun _ => 0) := by simpa [encoding] using hmem
  subst word
  exact ⟨0, by decide⟩

/-- The former two-codeword premise is impossible for this admitted encoding. -/
theorem singleton_not_two :
    ¬ ∃ x y : Codeword 1 2, x ∈ encoding.code ∧ y ∈ encoding.code ∧ x ≠ y := by
  rintro ⟨x, y, hx, hy, hne⟩
  have hx' : x = (fun _ => 0) := by simpa [encoding] using hx
  have hy' : y = (fun _ => 0) := by simpa [encoding] using hy
  exact hne (hx'.trans hy'.symm)

/-- The single available epoch is active. -/
@[expose] def whole : NonemptyInterval (Fin (2 ^ 0)) := ⟨(0, 0), by decide⟩

private def starts (b : Bool) (_ : Fin 1) (_ : Fin 1) := b

private def fillers : Fillers whole Bool := fun _ => false

private def honest (b : Bool) : GXMSS.Signature Unit Bool 0 1 :=
  GXMSS.Interval.signatureOfWord hash whole
    (GXMSS.Interval.intervalKeys hash whole () (starts b) fillers).2 0 ((fun _ => 0), ())

private def flip (sig : GXMSS.Signature Unit Bool 0 1) : GXMSS.Signature Unit Bool 0 1 :=
  { sig with ots := fun i => !sig.ots i }

private def source (b : Bool) : ChainSpliceResult Unit Bool Unit Unit 0 1 :=
  let (pk, sk) := GXMSS.Interval.intervalKeys hash whole () (starts b) fillers
  ⟨pk, sk.complete, (0, (), flip (honest b)),
    Function.update emptyHistory 0 (some ((), some (honest b)))⟩

/-- Both the honest and altered signatures verify at the same message/randomizer pair. -/
private theorem two_valid_signatures (b : Bool) :
    GXMSS.verify hash encoding (source b).pk 0 () (honest b) = true ∧
      GXMSS.verify hash encoding (source b).pk 0 () (flip (honest b)) = true ∧
      honest b ≠ flip (honest b) := by
  cases b <;> decide

/-- Exact signature-pair freshness accepts the alternate OTS at the already consumed epoch. -/
private theorem active_strong_forgery (b : Bool) :
    activeMatchingEvent hash encoding 1 whole
      (GXMSS.Interval.intervalKeys hash whole () (starts b) fillers).2
      ((source b).pk, (source b).forgery, (source b).history) = true := by
  cases b <;> decide

/-- One actual signing request is followed by an altered signature at the same pair. -/
def adversary : UnforgeableAdversary unifSpec (GXMSS.PublicKey Unit Bool) (Fin 1) Unit
    (GXMSS.Signature Unit Bool 0 1) where
  forge _ := do
    let sig ← (unifSpec + signingSpec (Fin 1) Unit (GXMSS.Signature Unit Bool 0 1)).query
      (.inr (0, ()))
    pure (0, (), flip (sig.getD ⟨(), fun _ => false, fun _ => false⟩))

/-- All requests are counted; this concrete program makes exactly one. -/
theorem one_request : SigningQueryBound 1 adversary := by
  intro pk
  suffices ∀ sig : Option (GXMSS.Signature Unit Bool 0 1),
      IsQueryBoundP (pure (0, (), flip (sig.getD ⟨(), fun _ => false, fun _ => false⟩)) :
        OracleComp (unifSpec + signingSpec (Fin 1) Unit (GXMSS.Signature Unit Bool 0 1))
          (Forgery (Fin 1) Unit (GXMSS.Signature Unit Bool 0 1)))
        (fun q => q.isRight = true) 0 by
    simpa [adversary] using this
  intro sig
  exact isQueryBoundP_pure _ _ _

/-- The strong-forgery witness is returned by the actual shared signing runner. -/
private theorem actual_source (b : Bool) :
    GXMSS.Interval.viewFromKeys hash encoding 1 whole adversary () (starts b) fillers =
      (do
        let _ ← ($ᵗ Unit : ProbComp Unit)
        let out := source b
        pure (out.pk, out.forgery, out.history)) := by
  cases b <;>
    dsimp only [GXMSS.Interval.viewFromKeys, SyncSignatureAlg.interactionWithKeys, adversary,
      Forgery, ExperimentResult] <;>
    simp only [runWithSigningOracle, runWithSigningKernel,
      run_simulateQ_query_bind, simulateQ_pure, StateT.run_pure] <;>
    dsimp only [StateT.run, StateT.bind, StateT.pure, signingKernelOracle] <;>
    simp [GXMSS.Interval.intervalScheme, GXMSS.Interval.intervalSign,
      IncomparableEncoding.retry_one, IncomparableEncoding.attempt, encoding, emptyHistory,
      record, NonemptyInterval.mem_def, whole, source, honest, flip, GXMSS.Interval.intervalKeys,
      map_eq_bind_pure_comp, bind_assoc]

/-- The public core applies to this singleton code without a two-codeword witness. -/
theorem singleton_core_bound :
    Pr{let p ← (GXMSS.Interval.intervalScheme hash encoding 1 whole).interactionWithSecretKey
        adversary}[
      activeMatchingEvent hash encoding 1 whole p.1 p.2 = true] ≤
      TargetCollisionResistance.advantage
        (encodingTargetCollisionReduction hash encoding 1 1 whole adversary) +
      SM_DT_TCR_Advantage
        (sameMessageRandomizerChainTargetCollisionReduction hash encoding 1 whole adversary) +
      SM_DT_TCR_Advantage (chainCutTargetCollisionReduction hash encoding 1 whole adversary) +
      SM_DT_PRE_Advantage
        (selectedChainPreimageReduction hash encoding 1 whole (by decide) (by decide) adversary) +
      SM_DT_UD_Advantage
        (chainUndetectabilityReduction hash encoding 1 whole
          (by decide) (by decide) adversary) := by
  have h := activeMatchingMass_le_advantages hash encoding 1 1 whole
    (by decide) (by decide) singleton_nonmaximum adversary one_request
  simpa [GXMSS.Interval.activeChainPositionCount, activeEpochCount, whole] using h

private def threeEpochs : NonemptyInterval (Fin (2 ^ 3)) := ⟨(2, 4), by decide⟩

/-- The three active epochs, two chains and seven positions give PRE coefficient 42.
The signed hybrid has seven hops, giving UD coefficient 294. -/
private theorem signed_coefficients {PP T X H M R : Type}
    [SampleableType H] [SampleableType R]
    [DecidableEq T] [DecidableEq X] [DecidableEq H] [DecidableEq M] [DecidableEq R]
    [DecidableEq (GXMSS.Signature R H 3 2)]
    (P : HashInstance PP T X H 3 3 2)
    (enc : IncomparableEncoding PP M R (Fin 8) 2 8) (K qs : ℕ) (hn : enc.NoMaximumOutput)
    (A : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H) (Fin 8) M
      (GXMSS.Signature R H 3 2)) (hq : SigningQueryBound qs A) :
    let ud := chainUndetectabilityReduction P enc K threeEpochs (by decide) (by decide) A
    (Pr{let p ← (GXMSS.Interval.intervalScheme P enc K threeEpochs).interactionWithSecretKey A}[
      activeMatchingEvent P enc K threeEpochs p.1 p.2 = true]).toReal ≤
      (TargetCollisionResistance.advantage
        (encodingTargetCollisionReduction P enc qs K threeEpochs A)).toReal +
      (SM_DT_TCR_Advantage
        (sameMessageRandomizerChainTargetCollisionReduction P enc K threeEpochs A)).toReal +
      (SM_DT_TCR_Advantage (chainCutTargetCollisionReduction P enc K threeEpochs A)).toReal +
      42 * (SM_DT_PRE_Advantage
        (chainPreimageReduction P enc K threeEpochs (by decide) (by decide) A)).toReal +
      294 * ((𝒟[SM_DT_UD_Experiment .real ud] {true}).toReal -
        (𝒟[SM_DT_UD_Experiment .ideal ud] {true}).toReal) := by
  have h := activeMatchingMass_le_signed_fixedFallback_advantages P enc K qs threeEpochs
    (by decide) (by decide) hn A hq
  norm_num [GXMSS.Interval.activeChainPositionCount, activeEpochCount, threeEpochs] at h ⊢
  exact h

end GXMSS.ActiveSecurityProbe

namespace GXMSS.ChainCollisionProbe
open ENNReal GXMSS.Reductions GXMSS.Interval.Reductions GXMSS.Interval.Reductions.Chain
open GXMSS.IntervalMerkle IncomparableEncoding OracleComp OracleSpec SyncSignatureAlg

local instance : NeZero (2 ^ 2 - 1) := ⟨by decide⟩

private def cutSource (failed : Bool) : ChainSpliceResult Unit Bool Bool Unit 0 2 :=
  let out := source false false false false
  let sk := (GXMSS.Interval.intervalKeys hash whole () (starts false false) fillers).2
  ⟨out.1, sk.complete, out.2.1, if failed then
    Function.update emptyHistory 0 (some (true, none)) else out.2.2⟩

/-- The successful signing record selects the first cut and a failed record selects the last.
Each wins with probability one sixth over the six active guesses. -/
private theorem selected_cut_probability (failed : Bool) :
    Pr{let selector ← ($ᵗ (ActiveSelector whole 2 2) : ProbComp _)}[
      intervalSelectedChainObservation hash encoding 1 whole fillers (activeGuess whole selector)
        (cutSource failed) = true] = (6 : ℝ≥0∞)⁻¹ := by
  let target : ActiveSelector whole 2 2 := (0, 0, if failed then 2 else 0)
  have hcut (s : ActiveSelector whole 2 2) :
      intervalSelectedChainObservation hash encoding 1 whole fillers (activeGuess whole s)
        (cutSource failed) = true ↔ s = target := by
    revert s
    cases failed <;> decide
  rw [prEvent_congr _ _ _ hcut, SampleableType.prEvent_uniformSample_eq_singleton]
  rfl

end GXMSS.ChainCollisionProbe
