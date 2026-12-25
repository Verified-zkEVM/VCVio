/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import HashSig.GXMSS.Interval.Scheme
public import HashSig.GXMSS.Security.Auxiliary.MerkleWitnesses
public import HashSig.GXMSS.Security.Interval.Auxiliary.Interaction
public import HashSig.GXMSS.Security.Interval.Auxiliary.MerkleWitnesses
public import HashSig.GXMSS.Security.Reductions.TargetRegistration.Tweaks
public import HashSig.GXMSS.Security.Reductions.TargetRegistration.Chains

/-!
# Registering the tree with fillers as target-collision targets

`merkleTargetCollisionAdversary` plays the SM-DT-TCR game of the scheme's hash. Before the public
seed is revealed it computes the chain endpoints and the tree with fillers through the challenge
oracle, so that every hash input of the key generation is a recorded target; it stops at each
frontier node, whose digest is a filler it samples. With the seed it runs the forger on the key
so obtained and searches the forgery's opening for a collision with a recorded target.

The registration is adaptive: each target is a hash input built from earlier answers. Its run
against the game's oracles records the positive chain steps of every epoch (`endpointTargets`)
followed by the hash inputs of the tree in left, right, parent order, and returns the endpoints
and the root of `GXMSS.Interval.intervalKeys`.
-/

public section

namespace GXMSS.Interval.Unforgeability

open OracleComp OracleSpec TweakableHash GXMSS.IntervalMerkle GXMSS.Reductions SyncSignatureAlg

variable {PP T X H M R : Type} {h w v : ℕ}

/-- The tree with fillers at height `z` and index `t`, as a program over the hash oracle: it
stops at every frontier node, whose digest is the filler, and otherwise hashes the endpoint vector
of a leaf or the digests of the two children. -/
private def prunedRootProgram (P : HashInstance PP T X H h w v) (I : NonemptyInterval (Fin (2 ^ h)))
    (endpoints : Fin (2 ^ h) → Fin v → H) (fillers : Fillers I H) :
    (z t : ℕ) → z ≤ h → (t + 1) * 2 ^ z ≤ 2 ^ h → OracleComp ((T × X) →ₒ H) H
  | 0, t, _, ht =>
      if hf : Subtree.IsInactiveFrontier I 0 t then pure (frontierValue I fillers 0 t hf)
      else
        have ht' : t < 2 ^ h := by simpa using ht
        liftM (((T × X) →ₒ H).query
          (P.treeTweak (0, ⟨t, ht'⟩), P.vectorInput (endpoints ⟨t, ht'⟩)))
  | z + 1, t, hz, ht =>
      if hf : Subtree.IsInactiveFrontier I (z + 1) t then
        pure (frontierValue I fillers (z + 1) t hf)
      else do
        let left ← prunedRootProgram P I endpoints fillers z (2 * t) (by omega)
          (PerfectMerkleTree.left_child_fits ht)
        let right ← prunedRootProgram P I endpoints fillers z (2 * t + 1) (by omega)
          (PerfectMerkleTree.right_child_fits ht)
        liftM (((T × X) →ₒ H).query
          (P.treeTweak (⟨z + 1, by omega⟩, ⟨t, (PerfectMerkleTree.subtree_legal hz ht).2⟩),
            P.pairInput (left, right)))

/-- Against the hash at a public seed, `prunedRootProgram` computes `prunedRoot`. -/
private theorem evalWithAnswerFn_prunedRootProgram
    (P : HashInstance PP T X H h w v) (I : NonemptyInterval (Fin (2 ^ h))) (pp : PP)
    (endpoints : Fin (2 ^ h) → Fin v → H) (fillers : Fillers I H)
    (z t : ℕ) (hz : z ≤ h) (ht : (t + 1) * 2 ^ z ≤ 2 ^ h) :
    evalWithAnswerFn (P.thf.evalImpl pp) (prunedRootProgram P I endpoints fillers z t hz ht) =
      prunedRoot P I pp endpoints fillers z t := by
  induction z generalizing t with
  | zero =>
    have ht' : t < 2 ^ h := by simpa using ht
    by_cases hf : Subtree.IsInactiveFrontier I 0 t
    · simp [prunedRootProgram, prunedRoot, hf]
    · simp [prunedRootProgram, prunedRoot, leaf, hf, ht', HashInstance.leafHash]
  | succ z ih =>
    have hlevel : z + 1 < h + 1 := by omega
    have hindex : t < 2 ^ h := (PerfectMerkleTree.subtree_legal hz ht).2
    by_cases hf : Subtree.IsInactiveFrontier I (z + 1) t
    · simp [prunedRootProgram, prunedRoot, hf]
    · simp [prunedRootProgram, prunedRoot, hf, hlevel, hindex, node, HashInstance.nodeHash, ih]

/-- The hash inputs of the tree with fillers below height `z` and index `t`, at a public seed, in
left, right, parent order: the queries of `prunedRootProgram` against the hash. -/
private def prunedTargetsAt (P : HashInstance PP T X H h w v) (I : NonemptyInterval (Fin (2 ^ h)))
    (pp : PP)
    (endpoints : Fin (2 ^ h) → Fin v → H) (fillers : Fillers I H)
    (z t : ℕ) (hz : z ≤ h) (ht : (t + 1) * 2 ^ z ≤ 2 ^ h) : List (T × X) :=
  (runLog (P.thf.evalImpl pp) (prunedRootProgram P I endpoints fillers z t hz ht)).map (·.1)

/-- A frontier node has no hash input. -/
private theorem prunedTargetsAt_of_isInactiveFrontier
    (P : HashInstance PP T X H h w v) (I : NonemptyInterval (Fin (2 ^ h))) (pp : PP)
    (endpoints : Fin (2 ^ h) → Fin v → H) (fillers : Fillers I H)
    (z t : ℕ) (hz : z ≤ h) (ht : (t + 1) * 2 ^ z ≤ 2 ^ h)
    (hf : Subtree.IsInactiveFrontier I z t) :
    prunedTargetsAt P I pp endpoints fillers z t hz ht = [] := by
  cases z <;> simp [prunedTargetsAt, prunedRootProgram, hf]

/-- A leaf that is not a frontier node has its endpoint vector as its hash input. -/
private theorem prunedTargetsAt_zero
    (P : HashInstance PP T X H h w v) (I : NonemptyInterval (Fin (2 ^ h))) (pp : PP)
    (endpoints : Fin (2 ^ h) → Fin v → H) (fillers : Fillers I H)
    (t : ℕ) (hz : 0 ≤ h) (ht : (t + 1) * 2 ^ 0 ≤ 2 ^ h)
    (hf : ¬ Subtree.IsInactiveFrontier I 0 t) :
    prunedTargetsAt P I pp endpoints fillers 0 t hz ht =
      [(P.treeTweak (0, ⟨t, by simpa using ht⟩),
        P.vectorInput (endpoints ⟨t, by simpa using ht⟩))] := by
  simp [prunedTargetsAt, prunedRootProgram, hf]

/-- A node above the leaves that is not a frontier node has the hash inputs of its two subtrees
followed by the pair of their digests. -/
private theorem prunedTargetsAt_succ
    (P : HashInstance PP T X H h w v) (I : NonemptyInterval (Fin (2 ^ h))) (pp : PP)
    (endpoints : Fin (2 ^ h) → Fin v → H) (fillers : Fillers I H)
    (z t : ℕ) (hz : z + 1 ≤ h) (ht : (t + 1) * 2 ^ (z + 1) ≤ 2 ^ h)
    (hf : ¬ Subtree.IsInactiveFrontier I (z + 1) t) :
    prunedTargetsAt P I pp endpoints fillers (z + 1) t hz ht =
      prunedTargetsAt P I pp endpoints fillers z (2 * t) (by omega)
          (PerfectMerkleTree.left_child_fits ht) ++
        prunedTargetsAt P I pp endpoints fillers z (2 * t + 1) (by omega)
          (PerfectMerkleTree.right_child_fits ht) ++
        [(P.treeTweak (⟨z + 1, by omega⟩, ⟨t, (PerfectMerkleTree.subtree_legal hz ht).2⟩),
          P.pairInput (prunedRoot P I pp endpoints fillers z (2 * t),
            prunedRoot P I pp endpoints fillers z (2 * t + 1)))] := by
  simp [prunedTargetsAt, prunedRootProgram, hf, runLog_bind, evalWithAnswerFn_prunedRootProgram]

/-- The tweaks of the hash inputs of a subtree are among its tree tweaks, in order. -/
private theorem map_fst_prunedTargetsAt_sublist
    (P : HashInstance PP T X H h w v) (I : NonemptyInterval (Fin (2 ^ h))) (pp : PP)
    (endpoints : Fin (2 ^ h) → Fin v → H) (fillers : Fillers I H)
    (z t : ℕ) (hz : z ≤ h) (ht : (t + 1) * 2 ^ z ≤ 2 ^ h) :
    List.Sublist ((prunedTargetsAt P I pp endpoints fillers z t hz ht).map Prod.fst)
      (merkleTweaks P z t) := by
  induction z generalizing t with
  | zero =>
    have ht' : t < 2 ^ h := by simpa using ht
    by_cases hf : Subtree.IsInactiveFrontier I 0 t
    · simp [prunedTargetsAt_of_isInactiveFrontier _ _ _ _ _ _ _ _ _ hf]
    · simp [prunedTargetsAt_zero _ _ _ _ _ _ _ _ hf, merkleTweaks, ht']
  | succ z ih =>
    by_cases hf : Subtree.IsInactiveFrontier I (z + 1) t
    · simp [prunedTargetsAt_of_isInactiveFrontier _ _ _ _ _ _ _ _ _ hf]
    · rw [prunedTargetsAt_succ _ _ _ _ _ _ _ _ _ hf, merkleTweaks, dite_eq_left ⟨hz, ht⟩,
        List.map_append, List.map_append]
      exact ((ih _ _ _).append (ih _ _ _)).append (List.Sublist.refl _)

/-- The hash inputs of the tree with fillers, at a public seed, in left, right, parent order. -/
private def prunedTargets (P : HashInstance PP T X H h w v) (I : NonemptyInterval (Fin (2 ^ h)))
    (pp : PP)
    (endpoints : Fin (2 ^ h) → Fin v → H) (fillers : Fillers I H) : List (T × X) :=
  prunedTargetsAt P I pp endpoints fillers h 0 le_rfl (by simp)

/-- The tweaks of the hash inputs of the tree with fillers are distinct. -/
private theorem prunedTargets_nodup
    (P : HashInstance PP T X H h w v) (I : NonemptyInterval (Fin (2 ^ h))) (pp : PP)
    (endpoints : Fin (2 ^ h) → Fin v → H) (fillers : Fillers I H) :
    ((prunedTargets P I pp endpoints fillers).map Prod.fst).Nodup :=
  (merkleTweaks_nodup P h 0).sublist
    (map_fst_prunedTargetsAt_sublist P I pp endpoints fillers h 0 le_rfl (by simp))

/-- The tree with fillers has at most as many hash inputs as the complete tree has nodes. -/
private theorem length_prunedTargets_le
    (P : HashInstance PP T X H h w v) (I : NonemptyInterval (Fin (2 ^ h))) (pp : PP)
    (endpoints : Fin (2 ^ h) → Fin v → H) (fillers : Fillers I H) :
    (prunedTargets P I pp endpoints fillers).length ≤ 2 ^ (h + 1) - 1 := by
  have h1 := (map_fst_prunedTargetsAt_sublist P I pp endpoints fillers h 0 le_rfl
    (by simp)).length_le
  rw [List.length_map] at h1
  exact h1.trans (length_merkleTweaks_le P h 0)

/-- A chain tweak is not the tweak of a hash input of the tree. -/
private theorem endpointTargets_prunedTargets_disjoint
    (P : HashInstance PP T X H h w v) (I : NonemptyInterval (Fin (2 ^ h))) (pp : PP)
    (starts endpoints : Fin (2 ^ h) → Fin v → H) (fillers : Fillers I H) :
    ∀ q ∈ endpointTargets P pp starts,
      ∀ r ∈ prunedTargets P I pp endpoints fillers, q.1 ≠ r.1 := by
  intro q hq r hr
  obtain ⟨c, hc⟩ := exists_chainTweak_of_mem_endpointTargets P pp starts hq
  have hrTweak : r.1 ∈ merkleTweaks P h 0 :=
    (map_fst_prunedTargetsAt_sublist P I pp endpoints fillers h 0 le_rfl (by simp)).subset
      (List.mem_map.mpr ⟨r, hr, rfl⟩)
  obtain ⟨level, index, hrEq, _, _, _⟩ :=
    mem_merkleTweaks_bounds P h 0 hrTweak
  rw [hc, hrEq]
  exact P.chain_ne_tree _ _

/-- The key material of the interval scheme as a program over the hash oracle: the endpoints of
every chain, then the tree with fillers. -/
private def keyProgram (P : HashInstance PP T X H h w v) (I : NonemptyInterval (Fin (2 ^ h)))
    (starts : Fin (2 ^ h) → Fin v → H) (fillers : Fillers I H) :
    OracleComp ((T × X) →ₒ H) ((Fin (2 ^ h) → Fin v → H) × H) := do
  let endpoints ← endpointsProgram P starts
  let root ← prunedRootProgram P I endpoints fillers h 0 le_rfl (by simp)
  return (endpoints, root)

private theorem evalWithAnswerFn_keyProgram (P : HashInstance PP T X H h w v)
    (I : NonemptyInterval (Fin (2 ^ h)))
    (pp : PP) (starts : Fin (2 ^ h) → Fin v → H) (fillers : Fillers I H) :
    evalWithAnswerFn (P.thf.evalImpl pp) (keyProgram P I starts fillers) =
      (GXMSS.endpoints P pp starts,
        GXMSS.IntervalMerkle.root P I pp (GXMSS.endpoints P pp starts) fillers) := by
  simp [keyProgram, evalWithAnswerFn_endpointsProgram, evalWithAnswerFn_prunedRootProgram,
    prunedRoot_eq_subtreeRoot, GXMSS.IntervalMerkle.root]

private theorem runLog_keyProgram (P : HashInstance PP T X H h w v)
    (I : NonemptyInterval (Fin (2 ^ h)))
    (pp : PP) (starts : Fin (2 ^ h) → Fin v → H) (fillers : Fillers I H) :
    (runLog (P.thf.evalImpl pp) (keyProgram P I starts fillers)).map (·.1) =
      endpointTargets P pp starts ++
        prunedTargets P I pp (GXMSS.endpoints P pp starts) fillers := by
  simp [keyProgram, runLog_bind, evalWithAnswerFn_endpointsProgram, runLog_endpointsProgram,
    prunedTargets, prunedTargetsAt]

/-- The state `merkleTargetCollisionAdversary` keeps between its phases: the sampled starts and
fillers, and the endpoints and root it obtained through the challenge oracle, if no query was
refused. -/
private structure IntervalTCRState (H : Type) (h v : ℕ) (I : NonemptyInterval (Fin (2 ^ h))) where
  starts : Fin (2 ^ h) → Fin v → H
  fillers : Fillers I H
  key : Option ((Fin (2 ^ h) → Fin v → H) × H)

private def tcrIntervalSetup [SampleableType H]
    (P : HashInstance PP T X H h w v) (I : NonemptyInterval (Fin (2 ^ h))) (capacity : ℕ) :
    OracleComp (unifSpec + (SM_DT_TCR_challengeSpec T X H +
      collectionSpec (SM_DT_TCR_Problem.standalone P.thf capacity).thColl))
      (IntervalTCRState H h v I) := do
  let starts ← OracleComp.liftComp (GXMSS.sampleStarts H h v) _
  let fillers ← OracleComp.liftComp (sampleFillers I H) _
  let key ← SM_DT_TCR_registerProgram (.standalone P.thf capacity) (keyProgram P I starts fillers)
  return ⟨starts, fillers, key⟩

/-- Run against the game's oracles, the setup samples the starts and the fillers, obtains the
endpoints and the root of `GXMSS.Interval.intervalKeys`, and records the positive chain steps
followed by the hash inputs of the tree with fillers. -/
private theorem tcrIntervalSetup_run [SampleableType H] [DecidableEq T]
    (P : HashInstance PP T X H h w v) (I : NonemptyInterval (Fin (2 ^ h))) (pp : PP) (capacity : ℕ)
    (hcap : (merkleTcrProblem P).numTargets ≤ capacity) :
    (simulateQ (SM_DT_TCR_oracles (.standalone P.thf capacity) pp)
      (tcrIntervalSetup P I capacity)).run ([], []) = (do
      let starts ← GXMSS.sampleStarts H h v
      let fillers ← sampleFillers I H
      let endpoints := GXMSS.endpoints P pp starts
      pure ((⟨starts, fillers, some (endpoints, GXMSS.IntervalMerkle.root P I pp endpoints
          fillers)⟩ : IntervalTCRState H h v I),
        endpointTargets P pp starts ++ prunedTargets P I pp endpoints fillers, [])) := by
  simp only [tcrIntervalSetup, simulateQ_bind, StateT.run_bind]
  rw [SM_DT_TCR_oracles_run_liftComp, bind_map_left]
  refine bind_congr fun starts => ?_
  rw [SM_DT_TCR_oracles_run_liftComp, bind_map_left]
  refine bind_congr fun fillers => ?_
  have hnodup : ((endpointTargets P pp starts ++
      prunedTargets P I pp (GXMSS.endpoints P pp starts) fillers).map Prod.fst).Nodup := by
    rw [List.map_append, List.nodup_append]
    refine ⟨nodup_map_fst_endpointTargets P pp starts, ?_, ?_⟩
    · exact prunedTargets_nodup P I pp (GXMSS.endpoints P pp starts) fillers
    · intro a ha b hb
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
      exact endpointTargets_prunedTargets_disjoint P I pp starts
        (GXMSS.endpoints P pp starts) fillers q hq r hr
  rw [SM_DT_TCR_registerProgram_run_of_fresh _ (runLog_keyProgram P I pp starts fillers) hnodup
    (by simp [TweakFresh, TweakReserved])
    (by
      have := length_prunedTargets_le P I pp (GXMSS.endpoints P pp starts) fillers
      refine le_trans ?_ hcap
      simpa [merkleTcrProblem, SM_DT_TCR_Problem.standalone] using this)]
  simp only [pure_bind, simulateQ_pure, StateT.run_pure, List.nil_append]
  rw [show (SM_DT_TCR_Problem.standalone P.thf capacity).th = P.thf from rfl,
    evalWithAnswerFn_keyProgram]

/-- The target and colliding input that `merkleTargetCollisionAdversary` returns, from the key
material and the result of the interaction: at an active epoch the collision of
`HashInstance.findMerkleCollision` between the forgery's opening and the key's, and at an inactive
one the collision of `MerkleWitnesses.findAboveFrontier` above the frontier node. Without a
collision it names the first target, with the start vector of epoch zero. -/
private def intervalMerkleCandidate [DecidableEq T] [DecidableEq X] [DecidableEq H]
    (P : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (I : NonemptyInterval (Fin (2 ^ h))) (pp : PP) (starts endpoints : Fin (2 ^ h) → Fin v → H)
    (fillers : Fillers I H)
    (out : ExperimentResult (GXMSS.PublicKey PP H)
      (Fin (2 ^ h)) M (GXMSS.Signature R H h v)) : ℕ × X :=
  let registered := endpointTargets P pp starts ++ prunedTargets P I pp endpoints fillers
  let (_, (e, msg, sig), _) := out
  let unused := (0, P.vectorInput (starts 0))
  match enc.encode pp msg sig.randomizer e with
  | none => unused
  | some word =>
    let recovered := fun i => P.chain pp e i (word i)
      (2 ^ w - 1 - (word i).val) (sig.ots i)
    if e ∈ I then
      match P.findMerkleCollision pp e (endpoints e) recovered
          (GXMSS.IntervalMerkle.authPath P I pp endpoints fillers e) sig.path with
      | none => unused
      | some collision =>
          (registered.idxOf (collision.tweak, collision.first), collision.second)
    else
      match GXMSS.Interval.MerkleWitnesses.findAboveFrontier P I pp endpoints
          fillers e recovered sig.path with
      | none => unused
      | some (q, first, second) =>
          let level := frontierLevel I e + q
          let index := e.val / 2 ^ level
          if hl : level < h + 1 then
            if hi : index < 2 ^ h then
              (registered.idxOf (P.treeTweak (⟨level, hl⟩, ⟨index, hi⟩), P.pairInput first),
                P.pairInput second)
            else unused
          else unused

/-- Before the seed is revealed, the reduction queries the positive chain steps and then the tree
hash inputs, stopping at the first refusal. If all are accepted, the endpoints and root form the
key on which it runs the forger after the seed is revealed. It returns the registered target and
colliding input found by `intervalMerkleCandidate`. -/
def merkleTargetCollisionAdversaryAtCapacity [SampleableType H] [SampleableType R]
    [DecidableEq T] [DecidableEq X] [DecidableEq H]
    (P : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K : ℕ)
    (I : NonemptyInterval (Fin (2 ^ h)))
    (A : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v)) (capacity : ℕ) :
    SM_DT_TCR_Adversary (.standalone P.thf capacity) where
  State := IntervalTCRState H h v I
  choose := tcrIntervalSetup P I capacity
  forge state pp :=
    match state.key with
    | none => pure (0, P.vectorInput (state.starts 0))
    | some (endpoints, root) => do
      let pk : GXMSS.PublicKey PP H := ⟨root, pp⟩
      let sk : IntervalSecretKey PP H h v I :=
        ⟨⟨pp, state.starts, endpoints⟩, state.fillers⟩
      let out ← (intervalScheme P enc K I).interactionWithKeys A pk sk
      return intervalMerkleCandidate P enc I pp state.starts endpoints state.fillers out

/-- The Merkle reduction at the complete tree's exact registration budget. -/
def merkleTargetCollisionAdversary [SampleableType H] [SampleableType R]
    [DecidableEq T] [DecidableEq X] [DecidableEq H]
    (P : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K : ℕ)
    (I : NonemptyInterval (Fin (2 ^ h)))
    (A : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v)) : SM_DT_TCR_Adversary (merkleTcrProblem P) :=
  merkleTargetCollisionAdversaryAtCapacity P enc K I A (merkleTcrProblem P).numTargets

/-- Every capacity that fits the complete tree gives the same Merkle collision experiment.
The setup registers the same targets in the same order and returns the same key to the forger. -/
theorem merkleTargetCollisionAdversaryAtCapacity_experiment_eq [SampleableType H] [SampleableType R]
    [DecidableEq T] [DecidableEq X] [DecidableEq H]
    (P : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K : ℕ)
    (I : NonemptyInterval (Fin (2 ^ h)))
    (A : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v)) {capacity : ℕ}
    (hcap : (merkleTcrProblem P).numTargets ≤ capacity) :
    SM_DT_TCR_Experiment (merkleTargetCollisionAdversaryAtCapacity P enc K I A capacity) =
      SM_DT_TCR_Experiment (merkleTargetCollisionAdversary P enc K I A) := by
  change _ = SM_DT_TCR_Experiment
    (merkleTargetCollisionAdversaryAtCapacity P enc K I A (merkleTcrProblem P).numTargets)
  unfold SM_DT_TCR_Experiment
  simp only [merkleTargetCollisionAdversaryAtCapacity]
  refine bind_congr fun pp => ?_
  rw [tcrIntervalSetup_run P I pp capacity hcap, tcrIntervalSetup_run P I pp _ le_rfl]
  rfl

end GXMSS.Interval.Unforgeability
