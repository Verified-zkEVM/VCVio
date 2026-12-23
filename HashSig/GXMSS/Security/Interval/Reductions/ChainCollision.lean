/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import HashSig.GXMSS.Security.Interval.Reductions.ChainPrograms
public import HashSig.GXMSS.Security.Reductions.TargetRegistration.Chains
import all HashSig.GXMSS.Security.Interval.Reductions.ChainPrograms
import all HashSig.GXMSS.Security.Interval.Reductions.SplicedView
import HashSig.GXMSS.Security.Interval.Reductions.EncodingSimulation

/-!
# Native interval encoding and chain collision bounds

The two target-collision adversaries register every positive chain step before learning the
hash seed. The first extracts a collision when the signed and forged message/randomizer pairs
agree but their OTS vectors differ. The second extracts a collision where the forged chain
at the first smaller digit fails to reach the honest value at the cut. These are Games 3 and 4
in the proof of Theorem 1 of [DKKW25](https://eprint.iacr.org/2025/055).

On a signing run with an active matching opening, either the encoding collides, one of these
two chain events occurs, or the forgery satisfies the chain remainder observation.
The combined adversary checks both candidates against one registration. The probability of a
collision at either candidate is bounded by its advantage in the native target-collision game.
-/

public section
namespace GXMSS.Reductions
open IncomparableEncoding ENNReal OracleComp OracleSpec TweakableHash
variable {PP T X H M R : Type} {h w v : ℕ}

/-- The stand-alone hash target-collision game with a budget of `2 ^ w` per chain. -/
@[expose] def chainTCRProblem (hash : HashInstance PP T X H h w v) :=
  SM_DT_TCR_Problem.standalone hash.thf ((2 ^ h) * v * (2 ^ w))

/-- The chain problem has room for all positive steps of all honest chains, including `w = 0`. -/
theorem chainProblem_capacity (hash : HashInstance PP T X H h w v) :
    (2 ^ h) * v * (2 ^ w - 1) ≤ (chainTCRProblem hash).numTargets := by
  change (2 ^ h) * v * (2 ^ w - 1) ≤ (2 ^ h) * v * 2 ^ w
  exact Nat.mul_le_mul_left ((2 ^ h) * v) (Nat.sub_le _ _)

end GXMSS.Reductions

namespace GXMSS.Interval.Reductions.Chain
open IncomparableEncoding ENNReal OracleComp OracleSpec TweakableHash
  GXMSS.Reductions GXMSS.Interval.Reductions GXMSS.IntervalMerkle SyncSignatureAlg
variable {PP T X H M R : Type} {h w v : ℕ}

private abbrev TCRSetupM (hash : HashInstance PP T X H h w v) (targets : ℕ) :=
  StateT (List (T × X)) (OracleComp (unifSpec + (SM_DT_TCR_challengeSpec T X H +
    collectionSpec (SM_DT_TCR_Problem.standalone hash.thf targets).thColl)))

/-- Submit one target and append it locally exactly when the authoritative oracle accepts it. -/
private def tcrEval (hash : HashInstance PP T X H h w v) (targets : ℕ)
    (tweak : T) (input : X) (fallback : H) : TCRSetupM hash targets H := do
  let answer ← liftM ((unifSpec + (SM_DT_TCR_challengeSpec T X H +
    collectionSpec (SM_DT_TCR_Problem.standalone hash.thf targets).thColl)).query
      (.inr (.inl (tweak, input))))
  match answer with
  | none => return fallback
  | some value =>
      let registered ← get
      set (registered ++ [(tweak, input)])
      return value

@[simps] private def registerStep (P : HashInstance PP T X H h w v) (cap : ℕ) (fallback : H) :
    QueryImpl ((T × X) →ₒ H) (TCRSetupM P cap) where
  toFun q := tcrEval P cap q.1 q.2 fallback

/-- If the native game accepts every query, the adversary and the game record the same targets. -/
private theorem register_eq_of_accepted {α : Type} [DecidableEq T]
    (P : HashInstance PP T X H h w v) (cap : ℕ) (pp : PP) (fallback : H)
    (prog : OracleComp ((T × X) →ₒ H) α) (qs last : List (T × X)) (tw tw' : List T) (a : α)
    (ha : (simulateQ (SM_DT_TCR_challengeOracle (.standalone P.thf cap) pp)
      (OptionalAnswer.program prog)).run (qs, tw) = pure (some a, last, tw')) :
    (simulateQ (SM_DT_TCR_oracles (.standalone P.thf cap) pp)
      ((simulateQ (registerStep P cap fallback) prog).run qs)).run (qs, tw) =
      pure ((a, last), last, tw') := by
  induction prog using OracleComp.inductionOn generalizing qs with
  | pure x =>
    simp only [OptionalAnswer.program_pure, simulateQ_pure, StateT.run_pure,
      PFunctor.FreeM.pure_inj, Prod.mk.injEq, Option.some.injEq] at ha
    obtain ⟨rfl, rfl, rfl⟩ := ha
    simp
  | query_bind q oa ih =>
    obtain ⟨t, m⟩ := q
    rw [OptionalAnswer.program_query_bind, simulateQ_bind, StateT.run_bind,
      simulateQ_spec_query] at ha
    by_cases hr : cap ≤ qs.length ∨ ¬ TweakFresh Prod.fst qs tw t
    · simp [SM_DT_TCR_challengeOracle_apply, SM_DT_TCR_Problem.standalone, hr] at ha
    · simp only [not_or, not_le, not_not] at hr
      have hg := SM_DT_TCR_challengeOracle_run_of_fresh
        (prob := SM_DT_TCR_Problem.standalone P.thf cap) (pk := pp) (m := m) hr.1 hr.2
      rw [hg, pure_bind] at ha
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
      have hreg :
          (simulateQ (SM_DT_TCR_oracles (.standalone P.thf cap) pp)
            (((registerStep P cap fallback) (t, m)).run qs)).run (qs, tw) =
            pure ((P.thf.eval pp t m, qs ++ [(t, m)]), qs ++ [(t, m)], tw) := by
        simp only [registerStep_apply, tcrEval, StateT.run_bind, StateT.run_monadLift, bind_assoc,
          simulateQ_bind, pure_bind]
        rw [SM_DT_TCR_oracles_run_challenge, hg, pure_bind]
        simp
        rfl
      rw [hreg, pure_bind]
      exact ih _ _ ha

/-- With enough room for every chain step, both target logs contain the honest hash inputs. -/
private theorem registerEndpoints_run [DecidableEq T] (P : HashInstance PP T X H h w v) (pp : PP)
    (starts : Fin (2 ^ h) → Fin v → H) (fallback : H) (cap : ℕ)
    (hc : 2 ^ h * v * (2 ^ w - 1) ≤ cap) :
    (simulateQ (SM_DT_TCR_oracles (.standalone P.thf cap) pp)
      ((simulateQ (registerStep P cap fallback) (endpointsProgram P starts)).run [])).run
        ([], []) = pure ((GXMSS.endpoints P pp starts, endpointTargets P pp starts),
                         endpointTargets P pp starts, []) := by
  apply register_eq_of_accepted
  have hlog : (runLog (P.thf.evalImpl pp) (endpointsProgram P starts)).map (·.1) =
      endpointTargets P pp starts := runLog_endpointsProgram P pp starts
  have h := SM_DT_TCR_challengeOracle_run_program_of_fresh
    (prob := SM_DT_TCR_Problem.standalone P.thf cap) (pk := pp) (qsChal := []) (twsColl := [])
    (endpointsProgram P starts) hlog (nodup_map_fst_endpointTargets P pp starts)
    (by simp [TweakFresh, TweakReserved]) (by simpa [SM_DT_TCR_Problem.standalone] using hc)
  simpa [SM_DT_TCR_Problem.standalone, evalWithAnswerFn_endpointsProgram] using h

private structure ChainState (T X H : Type) (h v : ℕ) (I : NonemptyInterval (Fin (2 ^ h))) where
  starts : Fin (2 ^ h) → Fin v → H
  endpoints : Fin (2 ^ h) → Fin v → H
  targets : List (T × X)
  fallback : H
  fillers : Fillers I H

private def chainSetup [SampleableType H]
    (P : HashInstance PP T X H h w v) (I : NonemptyInterval (Fin (2 ^ h))) :
    OracleComp (unifSpec + (SM_DT_TCR_challengeSpec T X H +
      collectionSpec (chainTCRProblem P).thColl)) (ChainState T X H h v I) := do
  let fallback ← liftComp ($ᵗ H) _
  let starts ← liftComp (GXMSS.sampleStarts H h v) _
  let (ys, targets) ← (simulateQ (registerStep P (chainTCRProblem P).numTargets fallback)
    (endpointsProgram P starts)).run []
  let fillers ← liftComp (sampleFillers I H) _
  return ⟨starts, ys, targets, fallback, fillers⟩

private theorem chainSetup_run [SampleableType H] [DecidableEq T]
    (P : HashInstance PP T X H h w v) (I : NonemptyInterval (Fin (2 ^ h))) (pp : PP) :
    (simulateQ (SM_DT_TCR_oracles (chainTCRProblem P) pp) (chainSetup P I)).run ([], []) = (do
      let fallback ← ($ᵗ H : ProbComp H)
      let starts ← GXMSS.sampleStarts H h v
      let fillers ← sampleFillers I H
      let targets := endpointTargets P pp starts
      pure ((⟨starts, GXMSS.endpoints P pp starts, targets, fallback, fillers⟩ :
        ChainState T X H h v I), targets, [])) := by
  unfold chainSetup chainTCRProblem
  simp only [simulateQ_bind, StateT.run_bind, SM_DT_TCR_oracles_run_liftComp,
    bind_map_left]
  apply bind_congr
  intro fallback
  apply bind_congr
  intro starts
  have h := registerEndpoints_run P pp starts fallback _ (chainProblem_capacity P)
  unfold chainTCRProblem at h
  erw [simulateQ_bind, StateT.run_bind, h, pure_bind]
  rw [simulateQ_bind, StateT.run_bind, SM_DT_TCR_oracles_run_liftComp]
  simp

/-- Every positive paper step of every honest chain occurs in the all-epoch endpoint traversal. -/
private theorem chainTarget_mem_endpointTargets (hash : HashInstance PP T X H h w v) (pp : PP)
    (starts : Fin (2 ^ h) → Fin v → H) (ep : Fin (2 ^ h)) (i : Fin v)
    (j : Fin (2 ^ w - 1)) :
    (hash.chainTweak (ep, i, ⟨j.val, by omega⟩),
      hash.digestInput (hash.chain pp ep i 0 j.val (starts ep i))) ∈
      endpointTargets hash pp starts := by
  simp only [endpointTargets, List.mem_flatten, List.mem_ofFn]
  refine ⟨(List.ofFn fun i : Fin v =>
    chainTargets hash pp ep i (starts ep i) (2 ^ w - 1) (by omega)).flatten, ?_, ?_⟩
  · exact ⟨ep, rfl⟩
  · simp only [List.mem_flatten, List.mem_ofFn]
    refine ⟨chainTargets hash pp ep i (starts ep i) (2 ^ w - 1) (by omega), ⟨i, rfl⟩, ?_⟩
    simp [chainTargets]

/-- Use the first unequal OTS coordinate to find two inputs that merge at the next chain step. -/
private def firstChainCandidate [DecidableEq T] [DecidableEq X] [DecidableEq H]
    (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (targets : List (T × X)) (fallbackDigest : H) (pp : PP)
    (out : ExperimentResult (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v)) : ℕ × X :=
  let fallback := (0, hash.digestInput fallbackDigest)
  let epoch := out.2.1.1
  let forgedMessage := out.2.1.2.1
  let forgedSignature := out.2.1.2.2
  match out.2.2 epoch with
  | some (msg, some signature) =>
    match enc.encode pp msg signature.randomizer epoch,
      enc.encode pp forgedMessage forgedSignature.randomizer epoch with
    | some honestWord, some forgedWord =>
      if honestWord = forgedWord then
        match (Fin.find? fun j => decide (signature.ots j ≠ forgedSignature.ots j)) with
        | none => fallback
        | some i =>
          match hash.findChainCollision pp epoch i (honestWord i)
              (2 ^ w - 1 - (honestWord i).val) (signature.ots i)
              (forgedSignature.ots i) with
          | none => fallback
          | some d =>
            let tweak := hash.chainTweak (epoch, i,
              ⟨(honestWord i).val + d.val, by omega⟩)
            let first := hash.digestInput
              (hash.chain pp epoch i (honestWord i) d (signature.ots i))
            let second := hash.digestInput
              (hash.chain pp epoch i (honestWord i) d (forgedSignature.ots i))
            (targets.idxOf (tweak, first), second)
      else fallback
    | _, _ => fallback
  | _ => fallback


/-- At the first smaller forged digit, advance to the signed digit and extract a chain merge. -/
private def secondChainCandidate [DecidableEq T] [DecidableEq X] [DecidableEq H]
    (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (targets : List (T × X)) (fallbackDigest : H) (pp : PP)
    (out : ExperimentResult (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v)) : ℕ × X :=
  let fallback := (0, hash.digestInput fallbackDigest)
  let ep := out.2.1.1
  let forgedMessage := out.2.1.2.1
  let forgedSignature := out.2.1.2.2
  match out.2.2 ep with
  | some (msg, some signature) =>
    match enc.encode pp msg signature.randomizer ep,
      enc.encode pp forgedMessage forgedSignature.randomizer ep with
    | some honestWord, some forgedWord =>
      match findLt forgedWord honestWord with
      | none => fallback
      | some i =>
        match hash.findChainCut pp ep i (forgedWord i) (honestWord i)
            (2 ^ w - 1) (signature.ots i) (forgedSignature.ots i) with
        | some (.inr d) =>
          let advanced := hash.chain pp ep i (forgedWord i)
            ((honestWord i).val - (forgedWord i).val) (forgedSignature.ots i)
          let tweak := hash.chainTweak (ep, i,
            ⟨(honestWord i).val + d.val, by omega⟩)
          let first := hash.digestInput
            (hash.chain pp ep i (honestWord i) d (signature.ots i))
          let second := hash.digestInput
            (hash.chain pp ep i (honestWord i) d advanced)
          (targets.idxOf (tweak, first), second)
        | _ => fallback
    | _, _ => fallback
  | _ => fallback


/-- The first unequal OTS coordinate yields a registered honest-first collision target. -/
private theorem firstChain_registeredTarget_wins
    [DecidableEq T] [DecidableEq X] [DecidableEq H]
    (hash : HashInstance PP T X H h w v) (pp : PP)
    (starts : Fin (2 ^ h) → Fin v → H) (ep : Fin (2 ^ h))
    (word : Codeword v (2 ^ w)) (honestOTS forgedOTS : Fin v → H)
    (hhonest : ∀ i, honestOTS i =
      hash.chain pp ep i 0 (word i) (starts ep i))
    (hend : ∀ i, hash.chain pp ep i (word i)
      (2 ^ w - 1 - (word i).val) (honestOTS i) =
        hash.chain pp ep i (word i)
          (2 ^ w - 1 - (word i).val) (forgedOTS i))
    (hne : honestOTS ≠ forgedOTS) :
    ∃ i : Fin v, ∃ d : Fin (2 ^ w - 1 - (word i).val),
      (Fin.find? fun j => decide (honestOTS j ≠ forgedOTS j)) = some i ∧
      hash.findChainCollision pp ep i (word i)
        (2 ^ w - 1 - (word i).val) (honestOTS i) (forgedOTS i) = some d ∧
      let tweak := hash.chainTweak (ep, i, ⟨(word i).val + d.val, by omega⟩)
      let first := hash.digestInput (hash.chain pp ep i (word i) d (honestOTS i))
      let second := hash.digestInput (hash.chain pp ep i (word i) d (forgedOTS i))
      SM_DT_TCR_IsCollision (chainTCRProblem hash) pp (endpointTargets hash pp starts)
        ((endpointTargets hash pp starts).idxOf (tweak, first), second) = true := by
  obtain ⟨different, hdifferent⟩ := Function.ne_iff.mp hne
  have hisome := Fin.isSome_find?_of_eq_true
    (p := fun j => decide (honestOTS j ≠ forgedOTS j))
    (i := different) (decide_eq_true hdifferent)
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hisome
  have hcoord := of_decide_eq_true (Fin.eq_true_of_find?_eq_some hi)
  have hdSome := hash.findChainCollision_isSome pp ep i (word i)
    (2 ^ w - 1 - (word i).val) (honestOTS i) (forgedOTS i) hcoord (hend i)
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hdSome
  refine ⟨i, d, hi, hd, ?_⟩
  let j : Fin (2 ^ w - 1) := ⟨(word i).val + d.val, by omega⟩
  have hprefix : hash.chain pp ep i (word i) d (honestOTS i) =
      hash.chain pp ep i 0 j.val (starts ep i) := by
    rw [hhonest i]
    simpa [j] using (hash.chain_add pp ep i 0 (word i).val d.val (starts ep i)).symm
  have hsound := hash.findChainCollision_hash_sound pp ep i (word i)
    (2 ^ w - 1 - (word i).val) (honestOTS i) (forgedOTS i)
    hd
  have hm := chainTarget_mem_endpointTargets hash pp starts ep i j
  rw [← hprefix] at hm
  exact SM_DT_TCR_isCollision_of_isCollision (prob := chainTCRProblem hash)
    (List.getElem?_idxOf hm) hsound
/-- A non-aligned designated cut supplies a registered honest-first target collision. -/
private theorem secondChain_registeredTarget_wins
    [DecidableEq T] [DecidableEq X] [DecidableEq H]
    (hash : HashInstance PP T X H h w v) (pp : PP)
    (starts : Fin (2 ^ h) → Fin v → H) (ep : Fin (2 ^ h))
    (honestWord forgedWord : Codeword v (2 ^ w))
    (honestOTS forgedOTS : Fin v → H) (i : Fin v)
    (hi : findLt forgedWord honestWord = some i)
    (hhonest : honestOTS i = hash.chain pp ep i 0 (honestWord i) (starts ep i))
    (hend : hash.chain pp ep i (honestWord i)
      (2 ^ w - 1 - (honestWord i).val) (honestOTS i) =
        hash.chain pp ep i (forgedWord i)
          (2 ^ w - 1 - (forgedWord i).val) (forgedOTS i))
    (hneCut : hash.chain pp ep i (forgedWord i)
      ((honestWord i).val - (forgedWord i).val) (forgedOTS i) ≠ honestOTS i) :
    ∃ d : Fin (2 ^ w - 1 - (honestWord i).val),
      hash.findChainCut pp ep i (forgedWord i) (honestWord i)
        (2 ^ w - 1) (honestOTS i) (forgedOTS i) = some (.inr d) ∧
      let advanced := hash.chain pp ep i (forgedWord i)
        ((honestWord i).val - (forgedWord i).val) (forgedOTS i)
      let tweak := hash.chainTweak (ep, i, ⟨(honestWord i).val + d.val, by omega⟩)
      let first := hash.digestInput (hash.chain pp ep i (honestWord i) d (honestOTS i))
      let second := hash.digestInput (hash.chain pp ep i (honestWord i) d advanced)
      SM_DT_TCR_IsCollision (chainTCRProblem hash) pp (endpointTargets hash pp starts)
        ((endpointTargets hash pp starts).idxOf (tweak, first), second) = true := by
  have hsome := hash.findChainCut_isSome_of_lt pp ep i (forgedWord i) (honestWord i)
    (findLt_sound hi) (honestOTS i) (forgedOTS i) hend
  obtain ⟨cut, hcut⟩ := Option.isSome_iff_exists.mp hsome
  cases cut with
  | inl u =>
    have hne : VCVio.Algorithms.IndexedChain.chain (hash.chainStep pp ep i)
        (forgedWord i) ((honestWord i).val - (forgedWord i).val) (forgedOTS i) ≠ honestOTS i :=
      hneCut
    simp [HashInstance.findChainCut, VCVio.Algorithms.IndexedChain.findCut, hne] at hcut
  | inr d =>
    refine ⟨d, hcut, ?_⟩
    let j : Fin (2 ^ w - 1) := ⟨(honestWord i).val + d.val, by omega⟩
    have hprefix : hash.chain pp ep i (honestWord i) d (honestOTS i) =
        hash.chain pp ep i 0 j.val (starts ep i) := by
      rw [hhonest]
      simpa [j] using
        (hash.chain_add pp ep i 0 (honestWord i).val d.val (starts ep i)).symm
    have hsound := hash.findChainCut_hash_sound pp ep i (forgedWord i)
      (honestWord i) (2 ^ w - 1) (honestOTS i) (forgedOTS i)
      hcut
    have hm := chainTarget_mem_endpointTargets hash pp starts ep i j
    rw [← hprefix] at hm
    exact SM_DT_TCR_isCollision_of_isCollision (prob := chainTCRProblem hash)
      (List.getElem?_idxOf hm) hsound

/-- Encoding collision experiment in the interval source signing interaction. -/
noncomputable def encodingCollisionExperiment
    [SampleableType H] [SampleableType R] [DecidableEq H] [DecidableEq M] [DecidableEq R]
    (P : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K : ℕ)
    (I : NonemptyInterval (Fin (2 ^ h)))
    (A : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v)) : ProbComp Bool :=
  intervalEncodingCollision enc I <$> (intervalScheme P enc K I).interaction A

/-- The encoding collision mass is bounded by `encodingTargetCollisionReduction`.
The pathwise budget counts failed, repeated and inactive signing requests. -/
theorem encodingCollisionMass_le_advantage
    [SampleableType H] [SampleableType R] [DecidableEq H] [DecidableEq M] [DecidableEq R]
    (P : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (qs K : ℕ)
    (I : NonemptyInterval (Fin (2 ^ h)))
    (A : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v))
    (hbound : SigningQueryBound qs A) :
    𝒟[encodingCollisionExperiment P enc K I A] {true} ≤
      TargetCollisionResistance.advantage
        (GXMSS.Interval.Reductions.encodingTargetCollisionReduction P enc qs K I A) := by
  simpa only [encodingCollisionExperiment, ← prEvent_eq_evalDist_singleton, prEvent_map]
    using intervalEncodingCollisionMass_le_advantage P enc qs K I A hbound

private def chainCollisionReduction
    [SampleableType H] [SampleableType R] [DecidableEq H]
    (P : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K : ℕ)
    (I : NonemptyInterval (Fin (2 ^ h)))
    (A : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v))
    (candidate : List (T × X) → H → PP → ExperimentResult (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v) → ℕ × X) :
    SM_DT_TCR_Adversary (chainTCRProblem P) where
  State := ChainState T X H h v I
  choose := chainSetup P I
  forge st pp := do
    let sk : IntervalSecretKey PP H h v I := ⟨⟨pp, st.starts, st.endpoints⟩, st.fillers⟩
    let pk : GXMSS.PublicKey PP H := ⟨root P I pp st.endpoints st.fillers, pp⟩
    let out ← (intervalScheme P enc K I).interactionWithKeys A pk sk
    return candidate st.targets st.fallback pp out

/-- When the message and randomizer agree, submit the second chain input at the registered
honest input of the first unequal OTS coordinate. -/
def sameMessageRandomizerChainTargetCollisionReduction
    [SampleableType H] [SampleableType R]
    [DecidableEq T] [DecidableEq X] [DecidableEq H]
    (P : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K : ℕ)
    (I : NonemptyInterval (Fin (2 ^ h)))
    (A : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v)) : SM_DT_TCR_Adversary (chainTCRProblem P) :=
  chainCollisionReduction P enc K I A (firstChainCandidate P enc)

/-- Register the chain inputs before learning the seed, then use the first smaller forged digit
to find a collision with one of those inputs. -/
def chainCutTargetCollisionReduction [SampleableType H] [SampleableType R]
    [DecidableEq T] [DecidableEq X] [DecidableEq H]
    (P : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K : ℕ)
    (I : NonemptyInterval (Fin (2 ^ h)))
    (A : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v)) : SM_DT_TCR_Adversary (chainTCRProblem P) :=
  chainCollisionReduction P enc K I A (secondChainCandidate P enc)

private noncomputable def sameMessageRandomizerChainCollisionEvent
    [SampleableType H] [SampleableType R] [DecidableEq H] [DecidableEq M] [DecidableEq R]
    [DecidableEq (GXMSS.Signature R H h v)]
    (P : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K : ℕ)
    (I : NonemptyInterval (Fin (2 ^ h)))
    (sk : IntervalSecretKey PP H h v I)
    (out : ExperimentResult (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v)) : Bool :=
  let (_, (epoch, message, signature), history) := out
  GXMSS.Interval.Unforgeability.activeMatchingEvent P enc K I sk out &&
    match history epoch with
    | some (first, some honest) =>
      decide ((first, honest.randomizer) = (message, signature.randomizer) ∧
        honest.ots ≠ signature.ots)
    | _ => false

private noncomputable def chainCutCollisionEvent
    [SampleableType H] [SampleableType R] [DecidableEq H] [DecidableEq M]
    [DecidableEq (GXMSS.Signature R H h v)]
    (P : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K : ℕ)
    (I : NonemptyInterval (Fin (2 ^ h)))
    (sk : IntervalSecretKey PP H h v I)
    (out : ExperimentResult (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v)) : Bool :=
  let (pk, (epoch, message, signature), history) := out
  GXMSS.Interval.Unforgeability.activeMatchingEvent P enc K I sk out &&
    match history epoch with
    | some (first, some honest) =>
      match enc.encode pk.seed first honest.randomizer epoch,
          enc.encode pk.seed message signature.randomizer epoch with
      | some honestWord, some forgedWord =>
        match findLt forgedWord honestWord with
        | none => false
        | some i => decide (P.chain pk.seed epoch i (forgedWord i)
            ((honestWord i).val - (forgedWord i).val) (signature.ots i) ≠ honest.ots i)
      | _, _ => false
    | _ => false

/-- Test the signing history for an active matching forgery with the signed message and
randomizer and a different OTS vector. -/
noncomputable def sameMessageRandomizerChainCollisionExperiment
    [SampleableType H] [SampleableType R] [DecidableEq H] [DecidableEq M] [DecidableEq R]
    [DecidableEq (GXMSS.Signature R H h v)]
    (P : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K : ℕ)
    (I : NonemptyInterval (Fin (2 ^ h)))
    (A : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v)) : ProbComp Bool :=
  (fun p => sameMessageRandomizerChainCollisionEvent P enc K I p.1 p.2) <$>
    (intervalScheme P enc K I).interactionWithSecretKey A

/-- Test whether a forged chain fails to reach the signed value at the designated cut. -/
noncomputable def chainCutCollisionExperiment
    [SampleableType H] [SampleableType R] [DecidableEq H] [DecidableEq M]
    [DecidableEq (GXMSS.Signature R H h v)]
    (P : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K : ℕ)
    (I : NonemptyInterval (Fin (2 ^ h)))
    (A : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v)) : ProbComp Bool :=
  (fun p => chainCutCollisionEvent P enc K I p.1 p.2) <$>
    (intervalScheme P enc K I).interactionWithSecretKey A

private theorem sameMessageRandomizerChainCandidate_wins_of_interval_collision
    [SampleableType H] [SampleableType R]
    [DecidableEq T] [DecidableEq X] [DecidableEq H] [DecidableEq M] [DecidableEq R]
    [DecidableEq (GXMSS.Signature R H h v)]
    (P : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K : ℕ)
    (I : NonemptyInterval (Fin (2 ^ h)))
    (A : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v)) (pp : PP)
    (starts : Fin (2 ^ h) → Fin v → H) (fillers : Fillers I H) (fallback : H)
    (out : ExperimentResult (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v))
    (hout : out ∈ support (GXMSS.Interval.viewFromKeys P enc K I A pp starts fillers))
    (hcollision : sameMessageRandomizerChainCollisionEvent P enc K I
      (intervalKeys P I pp starts fillers).2 out = true) :
    let registered := endpointTargets P pp starts
    SM_DT_TCR_IsCollision (chainTCRProblem P) pp registered
      (firstChainCandidate P enc registered fallback pp out) = true := by
  have hpk := (intervalScheme P enc K I).fst_eq_of_mem_support_interactionWithKeys A _ _ hout
  rcases out with ⟨pk, ⟨epoch, message, signature⟩, history⟩
  dsimp only at hpk
  subst pk
  simp only [sameMessageRandomizerChainCollisionEvent, Bool.and_eq_true] at hcollision
  have hactive := hcollision.1
  cases hrecord : history epoch with
  | none => simp [hrecord] at hcollision
  | some entry =>
    rcases entry with ⟨first, answer⟩
    cases answer with
    | none => simp [hrecord] at hcollision
    | some honest =>
      have hp : (first, honest.randomizer) = (message, signature.randomizer) ∧
          honest.ots ≠ signature.ots := by
        simpa [hrecord] using hcollision.2
      obtain ⟨wr, hsig, hword⟩ := viewFromKeys_successful_record_signature P enc K I A pp
        starts fillers (_, (epoch, message, signature), history) hout
        epoch first honest hrecord
      have hhonestWord : enc.encode pp first honest.randomizer epoch = some wr.1 := by
        rw [hsig]
        exact hword
      have hforgedWord : enc.encode pp message signature.randomizer epoch = some wr.1 := by
        have hm : first = message := congrArg Prod.fst hp.1
        have hr : honest.randomizer = signature.randomizer := congrArg Prod.snd hp.1
        simpa only [← hm, ← hr] using hhonestWord
      have hopen : GXMSS.endpoints P pp starts epoch =
          fun i => P.chain pp epoch i (wr.1 i)
            (2 ^ w - 1 - (wr.1 i).val) (signature.ots i) := by
        simp only [GXMSS.Interval.Unforgeability.activeMatchingEvent, intervalKeys,
          hforgedWord, Bool.and_eq_true] at hactive
        exact congrArg Prod.fst (of_decide_eq_true hactive.2).2
      have hhonestOTS : ∀ i, honest.ots i =
          P.chain pp epoch i 0 (wr.1 i) (starts epoch i) := by
        intro i
        simp [hsig, GXMSS.Interval.signatureOfWord, GXMSS.signatureOfWord,
          intervalKeys]
      have hend : ∀ i, P.chain pp epoch i (wr.1 i)
          (2 ^ w - 1 - (wr.1 i).val) (honest.ots i) =
            P.chain pp epoch i (wr.1 i)
              (2 ^ w - 1 - (wr.1 i).val) (signature.ots i) := by
        intro i
        rw [hhonestOTS i, P.chain_complete_digit]
        exact congrFun hopen i
      obtain ⟨i, d, hi, hd,
        hvalid⟩ := firstChain_registeredTarget_wins P pp starts epoch
        wr.1 honest.ots signature.ots hhonestOTS hend hp.2
      simp only [firstChainCandidate, hrecord, hhonestWord,
        hforgedWord, ↓reduceIte]
      rw [hi]
      dsimp only
      rw [hd]
      exact hvalid

private theorem chainCutCandidate_wins_of_interval_collision
    [SampleableType H] [SampleableType R]
    [DecidableEq T] [DecidableEq X] [DecidableEq H] [DecidableEq M]
    [DecidableEq (GXMSS.Signature R H h v)]
    (P : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K : ℕ)
    (I : NonemptyInterval (Fin (2 ^ h)))
    (A : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v)) (pp : PP)
    (starts : Fin (2 ^ h) → Fin v → H) (fillers : Fillers I H) (fallback : H)
    (out : ExperimentResult (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v))
    (hout : out ∈ support (GXMSS.Interval.viewFromKeys P enc K I A pp starts fillers))
    (hcollision : chainCutCollisionEvent P enc K I
      (intervalKeys P I pp starts fillers).2 out = true) :
    let registered := endpointTargets P pp starts
    SM_DT_TCR_IsCollision (chainTCRProblem P) pp registered
      (secondChainCandidate P enc registered fallback pp out) = true := by
  have hpk := (intervalScheme P enc K I).fst_eq_of_mem_support_interactionWithKeys A _ _ hout
  rcases out with ⟨pk, ⟨epoch, message, signature⟩, history⟩
  dsimp only at hpk
  subst pk
  simp only [chainCutCollisionEvent, Bool.and_eq_true] at hcollision
  have hactive := hcollision.1
  cases hrecord : history epoch with
  | none => simp [hrecord] at hcollision
  | some entry =>
    rcases entry with ⟨first, answer⟩
    cases answer with
    | none => simp [hrecord] at hcollision
    | some honest =>
      obtain ⟨wr, hsig, hword⟩ := viewFromKeys_successful_record_signature P enc K I A pp
        starts fillers (_, (epoch, message, signature), history) hout
        epoch first honest hrecord
      have hhonestWord : enc.encode pp first honest.randomizer epoch = some wr.1 := by
        rw [hsig]
        exact hword
      cases hforgedWord : enc.encode pp message signature.randomizer epoch with
      | none =>
        simp [hrecord, intervalKeys, hhonestWord,
          hforgedWord] at hcollision
      | some forgedWord =>
        cases hi : findLt forgedWord wr.1 with
        | none =>
          simp [hrecord, intervalKeys, hhonestWord,
            hforgedWord, hi] at hcollision
        | some i =>
          have hneCut : P.chain pp epoch i (forgedWord i)
              ((wr.1 i).val - (forgedWord i).val) (signature.ots i) ≠ honest.ots i := by
            have hcut := hcollision.2
            simp only [hrecord, intervalKeys, hhonestWord,
              hforgedWord, hi] at hcut
            exact of_decide_eq_true hcut
          have hopen : GXMSS.endpoints P pp starts epoch =
              fun i => P.chain pp epoch i (forgedWord i)
                (2 ^ w - 1 - (forgedWord i).val) (signature.ots i) := by
            simp only [GXMSS.Interval.Unforgeability.activeMatchingEvent, intervalKeys,
              hforgedWord, Bool.and_eq_true] at hactive
            exact congrArg Prod.fst (of_decide_eq_true hactive.2).2
          have hhonestOTS : honest.ots i =
              P.chain pp epoch i 0 (wr.1 i) (starts epoch i) := by
            simp [hsig, GXMSS.Interval.signatureOfWord, GXMSS.signatureOfWord,
              intervalKeys]
          have hend : P.chain pp epoch i (wr.1 i)
              (2 ^ w - 1 - (wr.1 i).val) (honest.ots i) =
                P.chain pp epoch i (forgedWord i)
                  (2 ^ w - 1 - (forgedWord i).val) (signature.ots i) := by
            rw [hhonestOTS, P.chain_complete_digit]
            exact congrFun hopen i
          obtain ⟨d, hd,
            hvalid⟩ := secondChain_registeredTarget_wins P pp starts epoch
            wr.1 forgedWord honest.ots signature.ots i hi hhonestOTS hend hneCut
          simpa [secondChainCandidate, hrecord, hhonestWord,
            hforgedWord,
            hi, hd] using hvalid

/-- On the common signing interaction, every observed collision implies a win for the candidate
that supplies its registered target and second input. -/
private theorem collisionMass_le_advantage
    [SampleableType H] [SampleableType R] [DecidableEq H] [DecidableEq X] [DecidableEq T]
    (P : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K : ℕ)
    (I : NonemptyInterval (Fin (2 ^ h)))
    (A : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v))
    (candidate : List (T × X) → H → PP → ExperimentResult (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v) → ℕ × X)
    (event : IntervalSecretKey PP H h v I →
      ExperimentResult (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v) → Bool)
    (wins : ∀ pp starts fillers fallback out,
      out ∈ support (GXMSS.Interval.viewFromKeys P enc K I A pp starts fillers) →
      event (intervalKeys P I pp starts fillers).2 out = true →
      SM_DT_TCR_IsCollision (chainTCRProblem P) pp (endpointTargets P pp starts)
        (candidate (endpointTargets P pp starts) fallback pp out) = true) :
    𝒟[(fun p => event p.1 p.2) <$>
    (intervalScheme P enc K I).interactionWithSecretKey A] {true} ≤
      SM_DT_TCR_Advantage (chainCollisionReduction P enc K I A candidate) := by
  rw [GXMSS.Interval.interactionWithSecretKey_eq_viewFromKeys]
  unfold SM_DT_TCR_Advantage SM_DT_TCR_Experiment chainCollisionReduction
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply, chainSetup_run]
  -- The reduction's public root is `root`, and `viewFromKeys` computes it with `prunedRoot`.
  simp only [GXMSS.IntervalMerkle.root, ← GXMSS.IntervalMerkle.prunedRoot_eq_subtreeRoot]
  apply evalDist_bind_apply_mono_of_support _ _ _ (measurableSet_singleton true)
  intro pp _
  rw [← evalDist_bind_const ($ᵗ H : ProbComp H)]
  apply evalDist_bind_apply_mono_of_support _ _ _ (measurableSet_singleton true)
  intro fallback _
  apply evalDist_bind_apply_mono_of_support _ _ _ (measurableSet_singleton true)
  intro starts _
  apply evalDist_bind_apply_mono_of_support _ _ _ (measurableSet_singleton true)
  intro fillers _
  apply evalDist_bind_apply_mono_of_support _ _ _ (measurableSet_singleton true)
  intro out hout
  by_cases he : event (intervalKeys P I pp starts fillers).2 out = true
  · simp [he, wins pp starts fillers fallback out hout he]
  · simp [Bool.eq_false_iff.mpr he]

/-- An active matching forgery with the same message and randomizer and a different OTS vector
gives the same-message adversary a target collision. -/
theorem sameMessageRandomizerChainCollisionMass_le_advantage
    [SampleableType H] [SampleableType R]
    [DecidableEq T] [DecidableEq X] [DecidableEq H] [DecidableEq M] [DecidableEq R]
    [DecidableEq (GXMSS.Signature R H h v)]
    (P : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K : ℕ)
    (I : NonemptyInterval (Fin (2 ^ h)))
    (A : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v)) :
    𝒟[sameMessageRandomizerChainCollisionExperiment P enc K I A] {true} ≤
      SM_DT_TCR_Advantage (sameMessageRandomizerChainTargetCollisionReduction P enc K I A) :=
  collisionMass_le_advantage P enc K I A (firstChainCandidate P enc) _
    (sameMessageRandomizerChainCandidate_wins_of_interval_collision P enc K I A)

/-- The chain-cut adversary wins on every designated-cut collision. -/
theorem chainCutCollisionMass_le_advantage
    [SampleableType H] [SampleableType R]
    [DecidableEq T] [DecidableEq X] [DecidableEq H] [DecidableEq M]
    [DecidableEq (GXMSS.Signature R H h v)]
    (P : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K : ℕ)
    (I : NonemptyInterval (Fin (2 ^ h)))
    (A : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v)) :
    𝒟[chainCutCollisionExperiment P enc K I A] {true} ≤
      SM_DT_TCR_Advantage (chainCutTargetCollisionReduction P enc K I A) :=
  collisionMass_le_advantage P enc K I A (secondChainCandidate P enc) _
    (chainCutCandidate_wins_of_interval_collision P enc K I A)

section

variable [DecidableEq T] [DecidableEq X] [DecidableEq H]
  (P : HashInstance PP T X H h w v)
  (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))

private def combinedChainCandidate (targets : List (T × X)) (fallback : H) (pp : PP)
    (out : ExperimentResult (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M (GXMSS.Signature R H h v)) :
    ℕ × X :=
  let first := firstChainCandidate P enc targets fallback pp out
  if SM_DT_TCR_IsCollision (chainTCRProblem P) pp targets first then first
  else secondChainCandidate P enc targets fallback pp out

private abbrev CandidateView (PP T X H M R : Type) (h v : ℕ) :=
  PP × List (T × X) × H × ExperimentResult (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
    (GXMSS.Signature R H h v)

private abbrev ChainCandidate (PP T X H M R : Type) (h v : ℕ) :=
  List (T × X) → H → PP → ExperimentResult (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
    (GXMSS.Signature R H h v) → ℕ × X

private def candidateWins (candidate : ChainCandidate PP T X H M R h v)
    (view : CandidateView PP T X H M R h v) : Bool :=
  let (pp, targets, fallback, out) := view
  SM_DT_TCR_IsCollision (chainTCRProblem P) pp targets (candidate targets fallback pp out)

private theorem combinedCandidateWins (view : CandidateView PP T X H M R h v) :
    candidateWins P (combinedChainCandidate P enc) view = true ↔
      candidateWins P (firstChainCandidate P enc) view = true ∨
      candidateWins P (secondChainCandidate P enc) view = true := by
  obtain ⟨pp, targets, fallback, out⟩ := view
  simp only [candidateWins, combinedChainCandidate]
  split <;> simp_all

variable [SampleableType H] [SampleableType R] (K : ℕ) (I : NonemptyInterval (Fin (2 ^ h)))
  (A : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
    (GXMSS.Signature R H h v))

/-- Register the honest chain targets once. On the resulting signing view, return the
same-payload candidate if it wins the public collision test, or the designated-cut candidate. -/
noncomputable def combinedChainTargetCollisionReduction : SM_DT_TCR_Adversary (chainTCRProblem P) :=
  chainCollisionReduction P enc K I A (combinedChainCandidate P enc)

private noncomputable def candidateView : ProbComp (CandidateView PP T X H M R h v) := do
  let pp ← P.thf.seedGen
  let fallback ← ($ᵗ H)
  let starts ← GXMSS.sampleStarts H h v
  let fillers ← sampleFillers I H
  let out ← GXMSS.Interval.viewFromKeys P enc K I A pp starts fillers
  return (pp, endpointTargets P pp starts, fallback, out)

private theorem candidateAdvantage (cand : ChainCandidate PP T X H M R h v) :
    SM_DT_TCR_Advantage (chainCollisionReduction P enc K I A cand) =
      Pr{let x ← candidateView P enc K I A}[candidateWins P cand x = true] := by
  have hexp : SM_DT_TCR_Experiment (chainCollisionReduction P enc K I A cand) =
      candidateWins P cand <$> candidateView P enc K I A := by
    unfold SM_DT_TCR_Experiment chainCollisionReduction candidateView
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply, chainSetup_run,
      GXMSS.Interval.viewFromKeys, intervalKeys_eq]
    rfl
  unfold SM_DT_TCR_Advantage
  rw [hexp, ← prEvent_eq_evalDist_singleton, prEvent_map]

/-- The combined adversary covers each individual candidate, including accidental fallback wins. -/
theorem max_le_combinedChainTargetCollisionAdvantage :
    max (SM_DT_TCR_Advantage (sameMessageRandomizerChainTargetCollisionReduction P enc K I A))
        (SM_DT_TCR_Advantage (chainCutTargetCollisionReduction P enc K I A)) ≤
      SM_DT_TCR_Advantage (combinedChainTargetCollisionReduction P enc K I A) := by
  unfold combinedChainTargetCollisionReduction sameMessageRandomizerChainTargetCollisionReduction
    chainCutTargetCollisionReduction
  simp only [candidateAdvantage, combinedCandidateWins, max_le_iff]
  exact ⟨prEvent_mono_of_support _ _ _ (fun _ _ => Or.inl),
    prEvent_mono_of_support _ _ _ (fun _ _ => Or.inr)⟩

/-- The combined win is covered by the two original candidates on a shared signing view. -/
theorem combinedChainTargetCollisionAdvantage_le_add :
    SM_DT_TCR_Advantage (combinedChainTargetCollisionReduction P enc K I A) ≤
      SM_DT_TCR_Advantage (sameMessageRandomizerChainTargetCollisionReduction P enc K I A) +
      SM_DT_TCR_Advantage (chainCutTargetCollisionReduction P enc K I A) := by
  unfold combinedChainTargetCollisionReduction sameMessageRandomizerChainTargetCollisionReduction
    chainCutTargetCollisionReduction
  simp only [candidateAdvantage, combinedCandidateWins]
  exact prEvent_or_le _ _ _

variable [DecidableEq M] [DecidableEq R] [DecidableEq (GXMSS.Signature R H h v)]

private theorem collisionUnion_le_advantage :
    𝒟[(fun p => sameMessageRandomizerChainCollisionEvent P enc K I p.1 p.2 ||
      chainCutCollisionEvent P enc K I p.1 p.2) <$>
      (intervalScheme P enc K I).interactionWithSecretKey A] {true} ≤
    SM_DT_TCR_Advantage (combinedChainTargetCollisionReduction P enc K I A) := by
  apply collisionMass_le_advantage P enc K I A (combinedChainCandidate P enc) (fun sk out =>
    sameMessageRandomizerChainCollisionEvent P enc K I sk out ||
      chainCutCollisionEvent P enc K I sk out)
  intro pp starts fillers fallback out hout hevent
  simp only [Bool.or_eq_true] at hevent
  unfold combinedChainCandidate
  dsimp only
  split
  · assumption
  · rename_i hn
    rcases hevent with ha | hb
    · exact False.elim (hn (sameMessageRandomizerChainCandidate_wins_of_interval_collision
        P enc K I A pp starts fillers fallback out hout ha))
    · exact chainCutCandidate_wins_of_interval_collision P enc K I A pp starts fillers fallback
        out hout hb

end

end GXMSS.Interval.Reductions.Chain

namespace GXMSS.Interval.Unforgeability
open IncomparableEncoding ENNReal OracleComp OracleSpec TweakableHash
  GXMSS.Reductions GXMSS.Interval.Reductions GXMSS.Interval.Reductions.Chain
  GXMSS.IntervalMerkle SyncSignatureAlg
variable {PP T X H M R : Type} {h w v : ℕ}

private noncomputable def intervalResultFromView {I : NonemptyInterval (Fin (2 ^ h))}
    (sk : IntervalSecretKey PP H h v I)
    (out : ExperimentResult (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v)) : ChainSpliceResult PP H M R h v :=
  ⟨out.1, sk.complete, out.2.1, out.2.2⟩

/-- Observe the chain remainder on the interval signing interaction with its secret key. -/
@[expose] noncomputable def activeRemainderExperiment
    [SampleableType H] [SampleableType R]
    [DecidableEq H] [DecidableEq M] [DecidableEq R]
    [DecidableEq (GXMSS.Signature R H h v)]
    (P : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K : ℕ)
    (I : NonemptyInterval (Fin (2 ^ h)))
    (A : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v)) : ProbComp Bool :=
  (fun p => intervalChainRemainderObservation P enc K I p.1.fillers
    ⟨p.2.1, p.1.complete, p.2.2.1, p.2.2.2⟩) <$>
      (intervalScheme P enc K I).interactionWithSecretKey A

private theorem activeMatching_partition_at_intervalKeys
    [SampleableType H] [SampleableType R]
    [DecidableEq H] [DecidableEq M] [DecidableEq R]
    [DecidableEq (GXMSS.Signature R H h v)]
    (P : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K : ℕ)
    (I : NonemptyInterval (Fin (2 ^ h)))
    (A : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v))
    (pp : PP) (starts : Fin (2 ^ h) → Fin v → H) (fillers : Fillers I H)
    (out : ExperimentResult (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v))
    (hout : out ∈ support (GXMSS.Interval.viewFromKeys P enc K I A pp starts fillers))
    (hactive : activeMatchingEvent P enc K I (intervalKeys P I pp starts fillers).2
      out = true) :
    intervalEncodingCollision enc I out = true ∨
      sameMessageRandomizerChainCollisionEvent
        P enc K I (intervalKeys P I pp starts fillers).2 out = true ∨
      chainCutCollisionEvent P enc K I (intervalKeys P I pp starts fillers).2 out = true ∨
      intervalChainRemainderObservation P enc K I fillers
        (intervalResultFromView (intervalKeys P I pp starts fillers).2 out) = true := by
  have hpk := (intervalScheme P enc K I).fst_eq_of_mem_support_interactionWithKeys A _ _ hout
  rcases out with ⟨pk, ⟨epoch, message, signature⟩, history⟩
  dsimp only at hpk
  subst pk
  by_cases hec : intervalEncodingCollision enc I
      ((intervalKeys P I pp starts fillers).1, (epoch, message, signature), history) = true
  · exact Or.inl hec
  by_cases hfirst : sameMessageRandomizerChainCollisionEvent P enc K I
      (intervalKeys P I pp starts fillers).2
      ((intervalKeys P I pp starts fillers).1, (epoch, message, signature), history) = true
  · exact Or.inr (Or.inl hfirst)
  have hremGate : (match history epoch with
      | some (first, some honest) => decide ((first, honest.randomizer) ≠
          (message, signature.randomizer) ∨ honest.ots = signature.ots)
      | _ => true) = true := by
    cases hs : history epoch with
    | none => rfl
    | some entry =>
      rcases entry with ⟨first, answer⟩
      cases answer with
      | none => rfl
      | some honest =>
        simpa only [sameMessageRandomizerChainCollisionEvent, hactive, hs, Bool.true_and,
          decide_eq_true_eq, not_and_or, not_not] using hfirst
  let result := intervalResultFromView (intervalKeys P I pp starts fillers).2
    ((intervalKeys P I pp starts fillers).1, (epoch, message, signature), history)
  by_cases hcut : designatedCutHolds P enc result = true
  · exact Or.inr (Or.inr (Or.inr (by
      simp only [intervalChainRemainderObservation, intervalResultFromView,
        Bool.and_eq_true, Bool.not_eq_true']
      refine ⟨⟨⟨?_, Bool.eq_false_iff.mpr hec⟩, hremGate⟩, hcut⟩
      exact hactive)))
  · right; right; left
    cases hs : history epoch with
    | none =>
      simp [result, intervalResultFromView, designatedCutHolds,
        forgedEpochSource, hs] at hcut
    | some entry =>
      rcases entry with ⟨first, answer⟩
      cases answer with
      | none =>
        simp [result, intervalResultFromView, designatedCutHolds,
          forgedEpochSource, hs] at hcut
      | some honest =>
        obtain ⟨wr, hsig, hh⟩ := viewFromKeys_successful_record_signature P enc K I A pp
          starts fillers (_, (epoch, message, signature), history) hout epoch first honest hs
        have hhonest : enc.encode pp first honest.randomizer epoch = some wr.1 := by
          rw [hsig]
          exact hh
        cases hf : enc.encode pp message signature.randomizer epoch with
        | none => simp [activeMatchingEvent, intervalKeys, hf] at hactive
        | some forgedWord =>
          have he : epoch ∈ I := by
            simp only [activeMatchingEvent, intervalKeys, hf,
              Bool.and_eq_true] at hactive
            exact (of_decide_eq_true hactive.2).1
          -- Equal words force the exact recorded message/signature pair, contradicting freshness.
          have hne : wr.1 ≠ forgedWord := by
            intro heq
            have hpair : (first, honest.randomizer) = (message, signature.randomizer) := by
              have hc := hec
              simp only [intervalEncodingCollision, he, ite_true, hs,
                intervalKeys, hhonest, hf, heq, true_and,
                decide_eq_true_eq, not_not] at hc
              exact hc
            have hots : honest.ots = signature.ots := by
              simpa only [hs, hpair, ne_eq, not_true_eq_false, false_or,
                decide_eq_true_eq] using hremGate
            have hpath : honest.path = signature.path := by
              have ha := hactive
              simp only [activeMatchingEvent, intervalKeys, hf,
                Bool.and_eq_true] at ha
              have hp := congrArg Prod.snd (of_decide_eq_true ha.2).2
              rw [hsig]
              exact hp
            have hsignature : honest = signature := by
              cases honest with
              | mk r ots path =>
                cases signature with
                | mk r' ots' path' =>
                  dsimp only at hpair hots hpath
                  have hr := congrArg Prod.snd hpair
                  cases hr; cases hots; cases hpath
                  rfl
            have hmsg := congrArg Prod.fst hpair
            have ha := hactive
            simp only [activeMatchingEvent, Bool.and_eq_true] at ha
            have hfresh := ha.1
            simp only [strongValid, Bool.and_eq_true] at hfresh
            change first = message at hmsg
            have hnot : first ≠ message := by
              intro hmessage
              have hf := hfresh.2
              simp only [strongFresh, hs, hsignature, decide_eq_true_eq] at hf
              exact hf (by rw [hmessage])
            exact hnot hmsg
          obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp (enc.incomparable.isSome_findLt
            (enc.mem_code_of_encode_eq_some hf) (enc.mem_code_of_encode_eq_some hhonest)
              (Ne.symm hne))
          have hneq : P.chain pp epoch i (forgedWord i)
              ((wr.1 i).val - (forgedWord i).val) (signature.ots i) ≠ honest.ots i := by
            simp only [result, intervalResultFromView, designatedCutHolds,
              forgedEpochSource, hs, intervalKeys, hhonest, hf, hi] at hcut
            intro heq
            exact hcut (decide_eq_true heq)
          unfold chainCutCollisionEvent
          dsimp only
          rw [hactive]
          simp only [hs, intervalKeys, hhonest, hf, hi, Bool.true_and]
          exact decide_eq_true hneq

private theorem activeMatchingPartition_union
    [SampleableType H] [SampleableType R]
    [DecidableEq H] [DecidableEq M] [DecidableEq R]
    [DecidableEq (GXMSS.Signature R H h v)]
    (P : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K : ℕ)
    (I : NonemptyInterval (Fin (2 ^ h)))
    (A : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v)) :
    Pr{let p ← (intervalScheme P enc K I).interactionWithSecretKey A}[
        activeMatchingEvent P enc K I p.1 p.2 = true] ≤
      𝒟[encodingCollisionExperiment P enc K I A] {true} +
        𝒟[(fun p => sameMessageRandomizerChainCollisionEvent P enc K I p.1 p.2 ||
          chainCutCollisionEvent P enc K I p.1 p.2) <$>
          (intervalScheme P enc K I).interactionWithSecretKey A] {true} +
        𝒟[activeRemainderExperiment P enc K I A] {true} := by
  have bound := prEvent_le_sum_of_support (Finset.univ : Finset (Fin 3))
    ((intervalScheme P enc K I).interactionWithSecretKey A)
    (fun p => activeMatchingEvent P enc K I p.1 p.2 = true)
    (fun i p => ![intervalEncodingCollision enc I p.2,
      sameMessageRandomizerChainCollisionEvent P enc K I p.1 p.2 ||
        chainCutCollisionEvent P enc K I p.1 p.2,
      intervalChainRemainderObservation P enc K I p.1.fillers
        (intervalResultFromView p.1 p.2)] i = true) (fun p hp ha => by
        rw [interactionWithSecretKey_eq_viewFromKeys] at hp
        simp only [mem_support_bind_iff, mem_support_pure_iff] at hp
        obtain ⟨pp, _, starts, _, fillers, _, out, hout, rfl⟩ := hp
        simpa only [Finset.mem_univ, true_and, Bool.or_eq_true, or_assoc, Fin.exists_fin_succ,
          Matrix.cons_val_zero,
          Matrix.cons_val_succ, IsEmpty.exists_iff, or_false,
          show (intervalKeys P I pp starts fillers).2.fillers = fillers from rfl] using
          activeMatching_partition_at_intervalKeys P enc K I A pp starts fillers out hout ha)
  rw [encodingCollisionExperiment, ← snd_map_interactionWithSecretKey, Functor.map_map]
  simpa [activeRemainderExperiment, intervalResultFromView, ← prEvent_eq_evalDist_singleton,
    prEvent_map,
    Function.comp_apply, Fin.sum_univ_three, add_assoc] using bound

/-- One registered chain adversary covers both collision events of an active matching forgery. -/
theorem activeMatchingMass_le_encoding_add_chainCollision_add_remainder
    [SampleableType H] [SampleableType R]
    [DecidableEq T] [DecidableEq X] [DecidableEq H] [DecidableEq M] [DecidableEq R]
    [DecidableEq (GXMSS.Signature R H h v)]
    (P : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K : ℕ)
    (I : NonemptyInterval (Fin (2 ^ h)))
    (A : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v)) :
    Pr{let p ← (intervalScheme P enc K I).interactionWithSecretKey A}[
        activeMatchingEvent P enc K I p.1 p.2 = true] ≤
      𝒟[encodingCollisionExperiment P enc K I A] {true} +
        SM_DT_TCR_Advantage (combinedChainTargetCollisionReduction P enc K I A) +
        𝒟[activeRemainderExperiment P enc K I A] {true} := by
  exact (activeMatchingPartition_union P enc K I A).trans
    (add_le_add_left (add_le_add_right (collisionUnion_le_advantage P enc K I A) _) _)

/-- Every active matching forgery gives an encoding collision, a same-message/randomizer
chain collision, a designated-cut collision, or a chain remainder. -/
theorem activeMatchingMass_le_collision_masses_add_remainder
    [SampleableType H] [SampleableType R]
    [DecidableEq H] [DecidableEq M] [DecidableEq R]
    [DecidableEq (GXMSS.Signature R H h v)]
    (P : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K : ℕ)
    (I : NonemptyInterval (Fin (2 ^ h)))
    (A : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v)) :
    Pr{let p ← (intervalScheme P enc K I).interactionWithSecretKey A}[
        activeMatchingEvent P enc K I p.1 p.2 = true] ≤
      𝒟[encodingCollisionExperiment P enc K I A] {true} +
        𝒟[sameMessageRandomizerChainCollisionExperiment P enc K I A] {true} +
        𝒟[chainCutCollisionExperiment P enc K I A] {true} +
        𝒟[activeRemainderExperiment P enc K I A] {true} := by
  have hu := prEvent_or_le ((intervalScheme P enc K I).interactionWithSecretKey A)
    (fun p => sameMessageRandomizerChainCollisionEvent P enc K I p.1 p.2 = true)
    (fun p => chainCutCollisionEvent P enc K I p.1 p.2 = true)
  apply (activeMatchingPartition_union P enc K I A).trans
  rw [add_assoc _ (𝒟[sameMessageRandomizerChainCollisionExperiment P enc K I A] {true})
    (𝒟[chainCutCollisionExperiment P enc K I A] {true})]
  apply add_le_add_left
  apply add_le_add_right
  simpa only [sameMessageRandomizerChainCollisionExperiment, chainCutCollisionExperiment,
    ← prEvent_eq_evalDist_singleton, prEvent_map, Bool.or_eq_true] using hu

end GXMSS.Interval.Unforgeability
