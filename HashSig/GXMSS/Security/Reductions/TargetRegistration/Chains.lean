/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module

public import HashSig.GXMSS.Scheme
public import VCVio.CryptoFoundations.HardnessAssumptions.TweakableHash.SMDTTCR

/-!
# The chain steps of key generation as targets

`merkleTcrProblem` is the target-collision problem that the Merkle reductions of generalized XMSS
play, with a target for every hash evaluation of key generation.

`chainProgram` and `endpointsProgram` compute a chain and the endpoints of every epoch through
queries to the hash oracle. Run against the hash at a public seed they return `HashInstance.chain`
and `GXMSS.endpoints`. From the start of a chain their queries are `chainTargets` and
`endpointTargets`: the positive steps of each chain, by epoch and then by chain label. The tweaks
of `endpointTargets` are distinct chain tweaks.
-/

public section

namespace GXMSS.Reductions

open OracleComp OracleSpec TweakableHash VCVio.Algorithms

variable {PP T X H : Type} {h w v : ℕ}

/-- The stand-alone target-collision problem of the scheme's hash, with a target for every hash
evaluation of the key generation of the complete tree: the `2 ^ w - 1` steps of each of the
`2 ^ h * v` chains, and the `2 ^ (h + 1) - 1` nodes of the tree. A tree with fillers hashes no
more, and as many only when every epoch is active. -/
@[expose, reducible] def merkleTcrProblem (P : HashInstance PP T X H h w v) :
    SM_DT_TCR_Problem Empty PP T X H :=
  .standalone P.thf (2 ^ h * v * (2 ^ w - 1) + (2 ^ (h + 1) - 1))

/-- For at least one chain, the full-tree target count fits the Merkle budget in
DKKW25, Theorem 1. -/
theorem merkleTcrProblem_numTargets_le
    (P : HashInstance PP T X H h w v) (hv : 0 < v) :
    (merkleTcrProblem P).numTargets ≤ 2 * (2 ^ h) * v * (2 ^ w) := by
  let N := 2 ^ h
  let D := 2 ^ w
  change N * v * (D - 1) + (2 ^ (h + 1) - 1) ≤ 2 * N * v * D
  have hv' : 1 ≤ v := hv
  have hd : D - 1 + 1 = D := Nat.sub_add_cancel (Nat.one_le_two_pow)
  have hnodes : 2 ^ (h + 1) - 1 ≤ 2 * (N * v) := by
    calc
      _ ≤ 2 * N := by simp [N, pow_succ, Nat.mul_comm]
      _ ≤ _ := by gcongr; simpa using Nat.mul_le_mul_left N hv'
  calc
    _ ≤ 2 * (N * v * (D - 1)) + 2 * (N * v) := by omega
    _ = 2 * N * v * (D - 1 + 1) := by ring
    _ = _ := by rw [hd]

/-- `s` steps of the chain of epoch `e` and label `i` from position `k`, each step a query to the
hash oracle. Past the last position a step is the identity, as for `HashInstance.chainStep`. -/
def chainProgram (P : HashInstance PP T X H h w v) (e : Fin (2 ^ h)) (i : Fin v) (k s : ℕ)
    (x : H) : OracleComp ((T × X) →ₒ H) H :=
  IndexedChain.chainM (fun j y =>
    if hj : j < 2 ^ w - 1 then
      liftM (((T × X) →ₒ H).query (P.chainTweak (e, i, ⟨j, hj⟩), P.digestInput y))
    else pure y) k s x

/-- The endpoints of every epoch and chain label, computed from the starts through the hash
oracle, by epoch and then by label. -/
def endpointsProgram (P : HashInstance PP T X H h w v) (starts : Fin (2 ^ h) → Fin v → H) :
    OracleComp ((T × X) →ₒ H) (Fin (2 ^ h) → Fin v → H) :=
  Fin.mOfFn (2 ^ h) fun e => Fin.mOfFn v fun i => chainProgram P e i 0 (2 ^ w - 1) (starts e i)

/-- Against the hash at a public seed, `chainProgram` computes the chain. -/
theorem evalWithAnswerFn_chainProgram (P : HashInstance PP T X H h w v) (pp : PP)
    (e : Fin (2 ^ h)) (i : Fin v) (k s : ℕ) (x : H) :
    evalWithAnswerFn (P.thf.evalImpl pp) (chainProgram P e i k s x) = P.chain pp e i k s x := by
  induction s with
  | zero => simp [chainProgram]
  | succ s ih =>
    rw [chainProgram, IndexedChain.chainM_succ, evalWithAnswerFn_bind, ← chainProgram, ih]
    conv_rhs => rw [HashInstance.chain, IndexedChain.chain_succ, ← HashInstance.chain,
      HashInstance.chainStep]
    split <;> simp

/-- Against the hash at a public seed, `endpointsProgram` computes the endpoints. -/
theorem evalWithAnswerFn_endpointsProgram (P : HashInstance PP T X H h w v) (pp : PP)
    (starts : Fin (2 ^ h) → Fin v → H) :
    evalWithAnswerFn (P.thf.evalImpl pp) (endpointsProgram P starts) =
      GXMSS.endpoints P pp starts := by
  rw [endpointsProgram, evalWithAnswerFn_fin_mOfFn]
  funext e
  rw [evalWithAnswerFn_fin_mOfFn]
  funext i
  exact evalWithAnswerFn_chainProgram P pp e i 0 (2 ^ w - 1) (starts e i)

/-- The hash inputs of the first `s` steps of a chain from its start, in order. Entry `j` is the
input of the step at position `j`, which the paper numbers `j + 1`. -/
@[expose] def chainTargets (P : HashInstance PP T X H h w v) (pp : PP)
    (e : Fin (2 ^ h)) (i : Fin v) (start : H) (s : ℕ) (hs : s ≤ 2 ^ w - 1) :
    List (T × X) :=
  List.ofFn fun j : Fin s =>
    (P.chainTweak (e, i, ⟨j.val, by omega⟩), P.digestInput (P.chain pp e i 0 j.val start))

@[simp] theorem length_chainTargets (P : HashInstance PP T X H h w v) (pp : PP)
    (e : Fin (2 ^ h)) (i : Fin v) (start : H) (s : ℕ) (hs : s ≤ 2 ^ w - 1) :
    (chainTargets P pp e i start s hs).length = s := by
  simp [chainTargets]

theorem chainTargets_succ (P : HashInstance PP T X H h w v) (pp : PP)
    (e : Fin (2 ^ h)) (i : Fin v) (start : H) (s : ℕ) (hs : s + 1 ≤ 2 ^ w - 1) :
    chainTargets P pp e i start (s + 1) hs =
      chainTargets P pp e i start s (by omega) ++
        [(P.chainTweak (e, i, ⟨s, by omega⟩), P.digestInput (P.chain pp e i 0 s start))] := by
  unfold chainTargets
  rw [List.ofFn_succ_last]
  rfl

/-- Against the hash at a public seed, the first `s` steps of a chain from its start query
`chainTargets`. -/
theorem runLog_chainProgram (P : HashInstance PP T X H h w v) (pp : PP)
    (e : Fin (2 ^ h)) (i : Fin v) (start : H) (s : ℕ) (hs : s ≤ 2 ^ w - 1) :
    (runLog (P.thf.evalImpl pp) (chainProgram P e i 0 s start)).map (·.1) =
      chainTargets P pp e i start s hs := by
  induction s with
  | zero => simp [chainProgram, chainTargets]
  | succ s ih =>
    have hlt : s < 2 ^ w - 1 := by omega
    rw [chainProgram, IndexedChain.chainM_succ, runLog_bind, ← chainProgram, List.map_append,
      ih (by omega), evalWithAnswerFn_chainProgram, zero_add, dite_eq_left hlt,
      chainTargets_succ P pp e i start s hs]
    simp

/-- The hash inputs of every positive chain step of the key, by epoch and then by chain label. -/
@[expose] def endpointTargets (P : HashInstance PP T X H h w v) (pp : PP)
    (starts : Fin (2 ^ h) → Fin v → H) : List (T × X) :=
  (List.ofFn fun e : Fin (2 ^ h) =>
    (List.ofFn fun i : Fin v =>
      chainTargets P pp e i (starts e i) (2 ^ w - 1) (by omega)).flatten).flatten

@[simp] theorem length_endpointTargets (P : HashInstance PP T X H h w v) (pp : PP)
    (starts : Fin (2 ^ h) → Fin v → H) :
    (endpointTargets P pp starts).length = (2 ^ h) * v * (2 ^ w - 1) := by
  simp [endpointTargets, List.length_flatten, List.sum_ofFn, Nat.mul_assoc]

/-- Against the hash at a public seed, `endpointsProgram` queries `endpointTargets`. -/
theorem runLog_endpointsProgram (P : HashInstance PP T X H h w v) (pp : PP)
    (starts : Fin (2 ^ h) → Fin v → H) :
    (runLog (P.thf.evalImpl pp) (endpointsProgram P starts)).map (·.1) =
      endpointTargets P pp starts := by
  simp only [endpointsProgram, endpointTargets, runLog_fin_mOfFn, List.map_flatten, List.map_ofFn,
    Function.comp_def, runLog_chainProgram P pp _ _ _ _ le_rfl]

/-- Every tweak of `endpointTargets` is a chain tweak. -/
theorem exists_chainTweak_of_mem_endpointTargets (P : HashInstance PP T X H h w v) (pp : PP)
    (starts : Fin (2 ^ h) → Fin v → H) {q : T × X} (hq : q ∈ endpointTargets P pp starts) :
    ∃ c, q.1 = P.chainTweak c := by
  simp only [endpointTargets, chainTargets, List.mem_flatten, List.mem_ofFn] at hq
  obtain ⟨_, ⟨e, rfl⟩, hq⟩ := hq
  simp only [List.mem_flatten, List.mem_ofFn] at hq
  obtain ⟨_, ⟨i, rfl⟩, hq⟩ := hq
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hq
  exact ⟨_, rfl⟩

/-- The tweaks of `endpointTargets` are distinct. -/
theorem nodup_map_fst_endpointTargets (P : HashInstance PP T X H h w v) (pp : PP)
    (starts : Fin (2 ^ h) → Fin v → H) :
    ((endpointTargets P pp starts).map Prod.fst).Nodup := by
  have hmap : (endpointTargets P pp starts).map Prod.fst =
      ((List.ofFn fun e : Fin (2 ^ h) => (List.ofFn fun i : Fin v =>
        List.ofFn fun j : Fin (2 ^ w - 1) => (e, i, j)).flatten).flatten).map P.chainTweak := by
    simp [endpointTargets, chainTargets, List.map_flatten, List.map_ofFn, Function.comp_def]
  rw [hmap]
  refine List.Nodup.map P.chainTweak.injective ?_
  rw [List.nodup_flatten]
  refine ⟨?_, ?_⟩
  · intro l hl
    obtain ⟨e, rfl⟩ := List.mem_ofFn.mp hl
    rw [List.nodup_flatten]
    refine ⟨?_, ?_⟩
    · intro l hl
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
      exact List.nodup_ofFn.mpr fun j j' hjj' => by simpa using hjj'
    · rw [List.pairwise_ofFn]
      intro i i' hii' c hc hc'
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hc
      obtain ⟨j', hj'⟩ := List.mem_ofFn.mp hc'
      exact hii'.ne (congrArg (fun c => c.2.1) hj').symm
  · rw [List.pairwise_ofFn]
    intro e e' hee' c hc hc'
    simp only [List.mem_flatten, List.mem_ofFn] at hc hc'
    obtain ⟨_, ⟨i, rfl⟩, hc⟩ := hc
    obtain ⟨_, ⟨i', rfl⟩, hc'⟩ := hc'
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hc
    obtain ⟨j', hj'⟩ := List.mem_ofFn.mp hc'
    exact hee'.ne (congrArg Prod.fst hj').symm

end GXMSS.Reductions
