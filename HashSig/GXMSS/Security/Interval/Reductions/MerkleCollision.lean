/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import HashSig.GXMSS.Security.Interval.Reductions.MerkleGames
public import HashSig.GXMSS.Security.Interval.Reductions.SourcePartition
import VCVio.CryptoFoundations.MerkleTree.Addressed.Congruence
import VCVio.CryptoFoundations.MerkleTree.Addressed.Query.Honest
import all HashSig.GXMSS.Security.Interval.Reductions.MerkleGames
import all HashSig.GXMSS.Security.Auxiliary.MerkleWitnesses

/-!
# A forgery that departs from the key's tree breaks target-collision resistance

`merkleTargetCollisionAdversary` registers every hash input of the key's tree with fillers as a
target of the SM-DT-TCR game. A strong forgery in the case `merkleObstructionEvent` recovers the
public root from an opening that differs from the key's: at an active epoch from the key's
opening itself, and at an inactive epoch in the digest at the frontier node. In both cases the
two climbs to the root meet in a collision whose first input is a registered target
(`HashInstance.findMerkleCollision`, `MerkleWitnesses.findAboveFrontier`).

`prEvent_merkleObstructionEvent_le_advantage` bounds the probability of the case, over one run of
the interaction with its secret key, by the target-collision advantage of that adversary.
-/

public section

namespace GXMSS.Interval.Unforgeability

open GXMSS.IntervalMerkle GXMSS.Interval.MerkleWitnesses GXMSS.Interval GXMSS.Reductions
open SyncSignatureAlg OracleSpec OracleComp TweakableHash

variable {PP T X H M R : Type} {h w v : ℕ}

/-- An active raw endpoint vector is registered even when inactive subtrees are pruned. -/
private theorem leafTarget_mem_prunedTargetsAt
    (P : HashInstance PP T X H h w v) (I : NonemptyInterval (Fin (2 ^ h))) (pp : PP)
    (endpoints : Fin (2 ^ h) → Fin v → H) (fillers : Fillers I H)
    (z t : ℕ) (hz : z ≤ h) (ht : (t + 1) * 2 ^ z ≤ 2 ^ h)
    (ep : Fin (2 ^ h)) (he : ep ∈ I) (hlower : t * 2 ^ z ≤ ep.val)
    (hupper : ep.val + 1 ≤ (t + 1) * 2 ^ z) :
    (P.treeTweak (0, ep), P.vectorInput (endpoints ep)) ∈
      prunedTargetsAt P I pp endpoints fillers z t hz ht := by
  have hmeet : ¬ Subtree.DisjointFromInterval I 0 ep.val := by
    rcases he with ⟨hfirst, hlast⟩
    simp only [Subtree.DisjointFromInterval, pow_zero, Nat.mul_one]
    omega
  induction z generalizing t with
  | zero =>
      have ht' : t < 2 ^ h := by simpa using ht
      have hf : ¬ Subtree.IsInactiveFrontier I 0 t :=
        fun hf => hmeet (hf.disjoint.of_contained (by simpa using hlower) (by simpa using hupper))
      have hep : ep = ⟨t, ht'⟩ := by
        apply Fin.ext
        change ep.val = t
        simp only [pow_zero, Nat.mul_one] at hlower hupper
        omega
      subst ep
      simp [prunedTargetsAt_zero _ _ _ _ _ _ _ _ hf]
  | succ z ih =>
      have hpow : 2 ^ (z + 1) = 2 ^ z * 2 := Nat.pow_succ _ _
      have hp : 0 < 2 ^ z := by positivity
      have hleft : (2 * t + 1) * 2 ^ z ≤ 2 ^ h := by
        rw [hpow] at ht
        nlinarith
      have hright : (2 * t + 1 + 1) * 2 ^ z ≤ 2 ^ h := by
        rw [hpow] at ht
        nlinarith
      have hlevel : z + 1 < h + 1 := by omega
      have hindex : t < 2 ^ h := (PerfectMerkleTree.subtree_legal hz ht).2
      have hf : ¬ Subtree.IsInactiveFrontier I (z + 1) t :=
        fun hf => hmeet (hf.disjoint.of_contained (by simpa using hlower) (by simpa using hupper))
      rw [prunedTargetsAt_succ _ _ _ _ _ _ _ _ _ hf]
      simp only [List.mem_append, List.mem_singleton]
      by_cases hside : ep.val < (2 * t + 1) * 2 ^ z
      · exact Or.inl (Or.inl (ih (t := 2 * t) (hz := by omega) (ht := hleft)
          (by rw [hpow] at hlower; nlinarith) (by omega)))
      · exact Or.inl (Or.inr (ih (t := 2 * t + 1) (hz := by omega) (ht := hright)
          (by omega) (by rw [hpow] at hupper; nlinarith)))

private theorem activeLeafTarget_mem_prunedTargets
    (P : HashInstance PP T X H h w v) (I : NonemptyInterval (Fin (2 ^ h))) (pp : PP)
    (endpoints : Fin (2 ^ h) → Fin v → H) (fillers : Fillers I H)
    (ep : Fin (2 ^ h)) (he : ep ∈ I) :
    (P.treeTweak (0, ep), P.vectorInput (endpoints ep)) ∈
      prunedTargets P I pp endpoints fillers := by
  unfold prunedTargets
  exact leafTarget_mem_prunedTargetsAt P I pp endpoints fillers h 0 le_rfl (by simp) ep he (by simp)
    (by simp)

private theorem nodeTarget_mem_prunedTargetsAt
    (P : HashInstance PP T X H h w v) (I : NonemptyInterval (Fin (2 ^ h))) (pp : PP)
    (endpoints : Fin (2 ^ h) → Fin v → H) (fillers : Fillers I H)
    (z t : ℕ) (hz : z ≤ h) (ht : (t + 1) * 2 ^ z ≤ 2 ^ h)
    (level : Fin (h + 1)) (index : Fin (2 ^ h))
    (hpos : 0 < level.val) (hlevelBound : level.val ≤ z)
    (hmeet : ¬ Subtree.DisjointFromInterval I level.val index.val)
    (hlower : t * 2 ^ z ≤ index.val * 2 ^ level.val)
    (hupper : (index.val + 1) * 2 ^ level.val ≤ (t + 1) * 2 ^ z) :
    (P.treeTweak (level, index), P.pairInput
      (subtreeRoot P I pp endpoints fillers (level.val - 1) (2 * index.val),
        subtreeRoot P I pp endpoints fillers (level.val - 1) (2 * index.val + 1))) ∈
      prunedTargetsAt P I pp endpoints fillers z t hz ht := by
  induction z generalizing t with
  | zero => omega
  | succ z ih =>
      have hpow : 2 ^ (z + 1) = 2 ^ z * 2 := Nat.pow_succ _ _
      have hp : 0 < 2 ^ z := by positivity
      have hleft : (2 * t + 1) * 2 ^ z ≤ 2 ^ h := by
        rw [hpow] at ht
        nlinarith
      have hright : (2 * t + 1 + 1) * 2 ^ z ≤ 2 ^ h := by
        rw [hpow] at ht
        nlinarith
      have htreeLevel : z + 1 < h + 1 := by omega
      have htreeIndex : t < 2 ^ h := (PerfectMerkleTree.subtree_legal hz ht).2
      have hf : ¬ Subtree.IsInactiveFrontier I (z + 1) t :=
        fun hf => hmeet (hf.disjoint.of_contained hlower hupper)
      rw [prunedTargetsAt_succ _ _ _ _ _ _ _ _ _ hf]
      simp only [List.mem_append, List.mem_singleton]
      by_cases htop : level.val = z + 1
      · have hindexEq : index.val = t := by
          have hpLevel : 0 < 2 ^ level.val := by positivity
          rw [htop] at hlower hupper
          nlinarith
        have hlevelEq : level = ⟨z + 1, htreeLevel⟩ := by
          apply Fin.ext
          exact htop
        have hindexFinEq : index = ⟨t, htreeIndex⟩ := by
          apply Fin.ext
          exact hindexEq
        subst level
        subst index
        exact Or.inr (by simp [prunedRoot_eq_subtreeRoot])
      · have hbelow : level.val ≤ z := by omega
        have hfactor : 2 ^ z = 2 ^ (z - level.val) * 2 ^ level.val := by
          rw [← Nat.pow_add, Nat.sub_add_cancel hbelow]
        by_cases hside : index.val < (2 * t + 1) * 2 ^ (z - level.val)
        · have hleftUpper : (index.val + 1) * 2 ^ level.val ≤
              (2 * t + 1) * 2 ^ z := by
            calc
              (index.val + 1) * 2 ^ level.val ≤
                  ((2 * t + 1) * 2 ^ (z - level.val)) * 2 ^ level.val :=
                Nat.mul_le_mul_right _ (by omega)
              _ = (2 * t + 1) * 2 ^ z := by rw [hfactor]; ring
          exact Or.inl (Or.inl (ih (t := 2 * t) (hz := by omega) (ht := hleft)
            hbelow (by rw [hpow] at hlower; nlinarith) hleftUpper))
        · have hrightLower : (2 * t + 1) * 2 ^ z ≤
              index.val * 2 ^ level.val := by
            calc
              (2 * t + 1) * 2 ^ z =
                  ((2 * t + 1) * 2 ^ (z - level.val)) * 2 ^ level.val := by
                rw [hfactor]
                ring
              _ ≤ index.val * 2 ^ level.val :=
                Nat.mul_le_mul_right _ (by omega)
          exact Or.inl (Or.inr (ih (t := 2 * t + 1) (hz := by omega) (ht := hright)
            hbelow hrightLower (by rw [hpow] at hupper; nlinarith)))

private theorem nodeTarget_mem_prunedTargets
    (P : HashInstance PP T X H h w v) (I : NonemptyInterval (Fin (2 ^ h))) (pp : PP)
    (endpoints : Fin (2 ^ h) → Fin v → H) (fillers : Fillers I H)
    (level : Fin (h + 1)) (index : Fin (2 ^ h)) (hpos : 0 < level.val)
    (hlegal : (index.val + 1) * 2 ^ level.val ≤ 2 ^ h)
    (hmeet : ¬ Subtree.DisjointFromInterval I level.val index.val) :
    (P.treeTweak (level, index), P.pairInput
      (subtreeRoot P I pp endpoints fillers (level.val - 1) (2 * index.val),
        subtreeRoot P I pp endpoints fillers (level.val - 1) (2 * index.val + 1))) ∈
      prunedTargets P I pp endpoints fillers := by
  unfold prunedTargets
  exact nodeTarget_mem_prunedTargetsAt P I pp endpoints fillers h 0 le_rfl (by simp) level index
    hpos (Nat.le_of_lt_succ level.isLt) hmeet (by simp) (by simpa using hlegal)

/-- Every hash query made by the key's opening at an active epoch is a registered target. -/
private theorem active_openingQueries_registered
    (P : HashInstance PP T X H h w v) (I : NonemptyInterval (Fin (2 ^ h))) (pp : PP)
    (endpoints : Fin (2 ^ h) → Fin v → H) (fillers : Fillers I H)
    (e : Fin (2 ^ h)) (he : e ∈ I) (target : T × X)
    (htarget : target ∈ P.merkleOpeningQueries pp e (endpoints e)
      (GXMSS.IntervalMerkle.authPath P I pp endpoints fillers e)) :
    target ∈ prunedTargets P I pp endpoints fillers := by
  simp only [HashInstance.merkleOpeningQueries, List.mem_cons, List.mem_map] at htarget
  rcases htarget with rfl | ⟨query, hquery, rfl⟩
  · exact activeLeafTarget_mem_prunedTargets P I pp endpoints fillers e he
  · let leaf := GXMSS.IntervalMerkle.leaf P I pp endpoints fillers
    let node := GXMSS.IntervalMerkle.node P I pp fillers
    let nh := PerfectMerkleTree.nodeHashAt node h 0
    let key := fun a => P.treeTweak (HashInstance.engineAddress a)
    let hash := fun t l r => TweakableHash.eval P.thf pp t (P.pairInput (l, r))
    let idx := BinaryTree.SkeletonLeafIndex.ofNat h e
    let ld := PerfectMerkleTree.leafData leaf h 0
    have hleaf : ld.get idx = P.leafHash pp e (endpoints e) := by
      simpa [ld, idx, Nat.div_eq_of_lt e.isLt, leaf,
        GXMSS.IntervalMerkle.leaf_isActive P I pp endpoints fillers e he] using
        PerfectMerkleTree.leafData_get_ofNat leaf h e
    have hpath : HashInstance.openingProof e
        (GXMSS.IntervalMerkle.authPath P I pp endpoints fillers e) =
        InductiveMerkleTree.generateProof (PerfectMerkleTree.tree leaf node h 0) idx := by
      apply Subtype.ext
      have hp : List.ofFn (GXMSS.IntervalMerkle.authPath P I pp endpoints fillers e) =
          PerfectMerkleTree.authPath leaf node e.val h := by
        apply List.ext_getElem
        · simp
        · intro i hi hj
          simp [GXMSS.IntervalMerkle.authPath, leaf, node]
      simp [HashInstance.openingProof, hp, PerfectMerkleTree.authPath,
        idx, Nat.div_eq_of_lt e.isLt]
    have hn : ∀ a, a.IsAncestorOf idx → ∀ l r, nh a l r = hash (key a) l r := by
      intro a ha l r
      have hai := PerfectMerkleTree.natAddr_index_of_isAncestorOf_ofNat ha
      rw [Nat.div_eq_of_lt e.isLt] at hai
      obtain ⟨hpos, hle⟩ := a.natAddr_height_pos_le 0
      change GXMSS.IntervalMerkle.node P I pp fillers (a.natAddr 0).height
        (a.natAddr 0).index l r = _
      rw [hai, GXMSS.IntervalMerkle.node_isActive_ancestor P I pp fillers e he _ hle]
      simp [hash, key, HashInstance.engineAddress, HashInstance.nodeHash, hai]
    have hqueries := AddressedMerkleTree.openingQueries_rekey id nh key hash key idx
      (P.leafHash pp e (endpoints e))
      (HashInstance.openingProof e (GXMSS.IntervalMerkle.authPath P I pp endpoints fillers e))
      (by intros; rfl) hn
    change query ∈ AddressedMerkleTree.openingQueries key hash idx
      (P.leafHash pp e (endpoints e)) _ at hquery
    rw [← hqueries] at hquery
    obtain ⟨original, horiginal, rfl⟩ := List.mem_map.mp hquery
    rw [hpath, ← hleaf] at horiginal
    obtain ⟨a, ha, haddr, hinput⟩ := AddressedMerkleTree.mem_openingQueries_honestTree
      id nh ld idx original horiginal
    have hai := PerfectMerkleTree.natAddr_index_of_isAncestorOf_ofNat ha
    rw [Nat.div_eq_of_lt e.isLt] at hai
    obtain ⟨hpos, hle⟩ := a.natAddr_height_pos_le 0
    let address := HashInstance.engineAddress a
    let level := address.1
    let index := address.2
    have hpos' : 0 < level.val := hpos
    have hlegal : (index.val + 1) * 2 ^ level.val ≤ 2 ^ h := by
      have bounds := PerfectMerkleTree.internalAddress_reachable h h 0 le_rfl (by simp) a
      have reachable := bounds.2
      exact reachable.2
    have hmeet : ¬ Subtree.DisjointFromInterval I level.val index.val := by
      change ¬ Subtree.DisjointFromInterval I (a.natAddr 0).height (a.natAddr 0).index
      rw [hai]
      exact Epoch.isActive_ancestor_not_disjointFromInterval I e he _
    rw [haddr, hinput]
    change (P.treeTweak (HashInstance.engineAddress a), P.pairInput
      (AddressedMerkleTree.childPairAt (PerfectMerkleTree.tree leaf node h 0) a)) ∈ _
    rw [PerfectMerkleTree.childPairAt_tree]
    exact nodeTarget_mem_prunedTargets P I pp endpoints fillers level index hpos' hlegal hmeet

/-- At an inactive epoch, the tree's pair of child digests at a node strictly above the frontier
node on the epoch's path is a registered target. -/
private theorem aboveFrontierTarget_mem_prunedTargets
    (P : HashInstance PP T X H h w v) (I : NonemptyInterval (Fin (2 ^ h))) (pp : PP)
    (endpoints : Fin (2 ^ h) → Fin v → H) (fillers : Fillers I H)
    (e : Fin (2 ^ h)) (q : ℕ) (hq : 0 < q) (hle : frontierLevel I e + q ≤ h) :
    let level := frontierLevel I e + q
    (P.treeTweak (⟨level, Nat.lt_succ_of_le hle⟩,
        ⟨e.val / 2 ^ level, (PerfectMerkleTree.ancestor_legal e level hle).2⟩),
      P.pairInput
        (subtreeRoot P I pp endpoints fillers (level - 1) (2 * (e.val / 2 ^ level)),
          subtreeRoot P I pp endpoints fillers (level - 1) (2 * (e.val / 2 ^ level) + 1))) ∈
      prunedTargets P I pp endpoints fillers :=
  nodeTarget_mem_prunedTargets P I pp endpoints fillers ⟨_, Nat.lt_succ_of_le hle⟩
    ⟨_, (PerfectMerkleTree.ancestor_legal e _ hle).2⟩ (Nat.add_pos_right _ hq)
    (PerfectMerkleTree.ancestor_reachable e _ (Nat.add_pos_right _ hq) hle).2.2
    (frontier_above_not_disjointFromInterval I e _ (Nat.lt_add_of_pos_right hq) hle)

section reduction

variable [SampleableType H] [SampleableType R] [DecidableEq T] [DecidableEq X] [DecidableEq H]
  (P : HashInstance PP T X H h w v) (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
  (K : ℕ) (I : NonemptyInterval (Fin (2 ^ h)))

/-- On a Merkle obstruction, the candidate that `merkleTargetCollisionAdversary` extracts wins
against the registered targets. -/
private theorem intervalMerkleCandidate_wins [DecidableEq M]
    [DecidableEq (GXMSS.Signature R H h v)] (pp : PP)
    (starts : Fin (2 ^ h) → Fin v → H) (fillers : Fillers I H)
    (out : ExperimentResult (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M (GXMSS.Signature R H h v))
    (hpk : out.1 = (intervalKeys P I pp starts fillers).1)
    (hob : merkleObstructionEvent P enc K I (intervalKeys P I pp starts fillers).2 out = true) :
    let endpoints := GXMSS.endpoints P pp starts
    let registered := endpointTargets P pp starts ++ prunedTargets P I pp endpoints fillers
    SM_DT_TCR_IsCollision (merkleTcrProblem P) pp registered
      (intervalMerkleCandidate P enc I pp starts endpoints fillers out) = true := by
  obtain ⟨pk, ⟨e, msg, sig⟩, history⟩ := out
  obtain rfl : pk = (intervalKeys P I pp starts fillers).1 := hpk
  let endpoints := GXMSS.endpoints P pp starts
  let registered := endpointTargets P pp starts ++ prunedTargets P I pp endpoints fillers
  have hsplit := hob
  simp only [merkleObstructionEvent, Bool.and_eq_true] at hsplit
  have hvfy : GXMSS.verify P enc (intervalKeys P I pp starts fillers).1 e msg sig = true := by
    have hs := hsplit.1
    simp only [strongValid, intervalScheme, Bool.and_eq_true] at hs
    exact hs.1
  cases hw : enc.encode pp msg sig.randomizer e with
  | none => simp [merkleObstructionEvent, intervalKeys, hw] at hob
  | some word =>
    let ys := fun i => P.chain pp e i (word i) (2 ^ w - 1 - (word i).val) (sig.ots i)
    have hroot : P.recoverRoot pp e ys sig.path = root P I pp endpoints fillers := by
      simp only [GXMSS.verify, intervalKeys_eq, keys, hw] at hvfy
      exact of_decide_eq_true hvfy
    by_cases he : e ∈ I
    · have hne : (endpoints e, authPath P I pp endpoints fillers e) ≠ (ys, sig.path) := by
        have hd := hsplit.2
        simp only [intervalKeys, hw, he, dite_true] at hd
        exact of_decide_eq_true hd
      have hr := (recoverRoot_authPath_isActive P I pp endpoints fillers e he).trans hroot.symm
      obtain ⟨collision, hc⟩ := Option.isSome_iff_exists.mp
        (P.findMerkleCollision_isSome pp e _ _ _ _ hne hr)
      have hm := active_openingQueries_registered P I pp endpoints fillers e he _
        (P.findMerkleCollision_mem_queries pp e _ _ _ _ hc).1
      have hlookup : registered[registered.idxOf (collision.tweak, collision.first)]? = some _ :=
        List.getElem?_idxOf (List.mem_append_right _ hm)
      have hwin := SM_DT_TCR_isCollision_of_isCollision (prob := merkleTcrProblem P) hlookup
        (P.findMerkleCollision_sound pp e _ _ _ _ hc)
      simpa only [intervalMerkleCandidate, hw, he, ite_true, ys, hc, registered, endpoints,
        intervalKeys, keys] using hwin
    · have hne : openingFrontierDigest P I pp e ys sig.path ≠ fillers (frontierOf I e he) := by
        have hd := hsplit.2
        simp only [intervalKeys, hw, he, dite_false] at hd
        exact of_decide_eq_true hd
      obtain ⟨q, second, hq, hle, hc, hneq, hhash⟩ := findAboveFrontier_oriented_sound
        P I pp endpoints fillers e he ys sig.path hroot hne
      dsimp only at hc hneq hhash
      have hm := aboveFrontierTarget_mem_prunedTargets P I pp endpoints fillers e q hq hle
      have hlookup := List.getElem?_idxOf (l := registered) (List.mem_append_right _ hm)
      have hl : frontierLevel I e + q < h + 1 := Nat.lt_succ_of_le hle
      have hi : e.val / 2 ^ (frontierLevel I e + q) < 2 ^ h :=
        (PerfectMerkleTree.ancestor_legal e _ hle).2
      have hwin : decide (P.pairInput second ≠ P.pairInput _ ∧
          P.thf.eval pp (P.treeTweak (⟨_, hl⟩, ⟨_, hi⟩)) (P.pairInput second) =
            P.thf.eval pp (P.treeTweak (⟨_, hl⟩, ⟨_, hi⟩)) (P.pairInput _)) = true :=
        decide_eq_true ⟨fun hh => hneq (P.pairInput.injective hh).symm, hhash.symm⟩
      simpa only [intervalMerkleCandidate, SM_DT_TCR_IsCollision, merkleTcrProblem,
        SM_DT_TCR_Problem.standalone, hw, he, ite_false, ys, hc, hl,
        hi, dite_true, hlookup, registered, endpoints, intervalKeys, keys] using hwin

variable (A : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
  (GXMSS.Signature R H h v))

/-- The target-collision experiment of `merkleTargetCollisionAdversary`, with the registration
phase replaced by the targets it records: the positive chain steps of every epoch followed by the
hash inputs of the tree with fillers. -/
private noncomputable def coupledMerkleWin : ProbComp Bool := do
  let pp ← P.thf.seedGen
  let starts ← GXMSS.sampleStarts H h v
  let fillers ← sampleFillers I H
  let endpoints := GXMSS.endpoints P pp starts
  let registered := endpointTargets P pp starts ++ prunedTargets P I pp endpoints fillers
  let out ← viewFromKeys P enc K I A pp starts fillers
  pure (SM_DT_TCR_IsCollision (merkleTcrProblem P) pp registered
    (intervalMerkleCandidate P enc I pp starts endpoints fillers out))

private theorem merkleExperiment_eq_coupledWin :
    SM_DT_TCR_Experiment (merkleTargetCollisionAdversary P enc K I A) =
      coupledMerkleWin P enc K I A := by
  change SM_DT_TCR_Experiment
    (merkleTargetCollisionAdversaryAtCapacity P enc K I A (merkleTcrProblem P).numTargets) = _
  unfold SM_DT_TCR_Experiment coupledMerkleWin
  simp only [merkleTargetCollisionAdversaryAtCapacity]
  refine bind_congr fun pp => ?_
  rw [tcrIntervalSetup_run P I pp _ le_rfl]
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun starts => ?_
  refine bind_congr fun fillers => ?_
  rw [viewFromKeys, intervalKeys_eq]
  rfl

/-- A forgery against the interval scheme is a Merkle obstruction, at the secret key of the
interaction, with probability at most the target-collision advantage of
`merkleTargetCollisionAdversary`. -/
theorem prEvent_merkleObstructionEvent_le_advantage [DecidableEq M]
    [DecidableEq (GXMSS.Signature R H h v)] :
    Pr{let p ← (intervalScheme P enc K I).interactionWithSecretKey A}[
        merkleObstructionEvent P enc K I p.1 p.2 = true] ≤
      SM_DT_TCR_Advantage (merkleTargetCollisionAdversary P enc K I A) := by
  rw [SM_DT_TCR_Advantage, ← prEvent_eq_evalDist_singleton,
    merkleExperiment_eq_coupledWin P enc K I A, interactionWithSecretKey_eq_viewFromKeys]
  unfold coupledMerkleWin
  refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun pp _ => ?_
  refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun starts _ => ?_
  refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun fillers _ => ?_
  refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun out hout => ?_
  have hpk := (intervalScheme P enc K I).fst_eq_of_mem_support_interactionWithKeys A _ _ hout
  rw [prEvent_pure, prEvent_pure]
  by_cases ho : merkleObstructionEvent P enc K I (intervalKeys P I pp starts fillers).2 out = true
  · rw [ite_eq_left ho, ite_eq_left (intervalMerkleCandidate_wins P enc K I pp starts fillers
      out hpk ho)]
  · rw [ite_eq_right ho]
    exact zero_le

/-- The strong unforgeability advantage against the interval scheme is at most the probability of
a forgery that matches the key at an active epoch, plus the target-collision advantage of
`merkleTargetCollisionAdversary`, plus, for each family of frontier nodes, the undetectability
advantage of `udAdversary` and the preimage advantage of `preAdversary`. -/
theorem strongUnforgeableAdvantage_le_activeMatching_add_advantages [DecidableEq M]
    [DecidableEq (GXMSS.Signature R H h v)] :
    strongUnforgeableAdvantage (intervalScheme P enc K I) ProbCompRuntime.probComp A ≤
      Pr{let p ← (intervalScheme P enc K I).interactionWithSecretKey A}[
          activeMatchingEvent P enc K I p.1 p.2 = true] +
        SM_DT_TCR_Advantage (merkleTargetCollisionAdversary P enc K I A) +
        (SM_DT_UD_Advantage (Filler.udAdversary P enc K I A .endpointVector) +
          SM_DT_PRE_Advantage (Filler.preAdversary P enc K I A .endpointVector)) +
        (SM_DT_UD_Advantage (Filler.udAdversary P enc K I A .childPair) +
          SM_DT_PRE_Advantage (Filler.preAdversary P enc K I A .childPair)) := by
  refine (strongUnforgeableAdvantage_le_source_advantages P enc K I A).trans ?_
  gcongr
  exact prEvent_merkleObstructionEvent_le_advantage P enc K I A

end reduction

end GXMSS.Interval.Unforgeability
