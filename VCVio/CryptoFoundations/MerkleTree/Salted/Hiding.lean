/-
Copyright (c) 2027 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/

module
public import VCVio.CryptoFoundations.MerkleTree.Salted.Defs
public import VCVio.CryptoFoundations.MerkleTree.Addressed.QueryBound
public import VCVio.CryptoFoundations.VectorCommitment.Hiding
public import VCVio.OracleComp.QueryTracking.RandomOracle.HiddenSeed.Reindex
import VCVio.EvalDist.Monad.DependentTable
import VCVio.OracleComp.Constructions.SampleableType.Measure
import VCVio.OracleComp.EvalDist.Measure
import VCVio.OracleComp.QueryTracking.SubSpec
import VCVio.OracleComp.SimSemantics.SimulateQ.Support

/-!
# Simulation hiding of the salted Merkle commitment

The salted Merkle commitment `SaltedMerkle.scheme enc d` is two-message hiding in the random
oracle model (`VectorCommitment.TwoMessageHiding`): against an adversary that makes at most `t`
oracle queries and opens exactly `q` of the `2 ^ d` positions, the two-message hiding advantage is
at most

`SaltedMerkle.hidingError d |Salt| q t = 2 (2 ^ d - q) (t + 2 * 2 ^ d - 2) / |Salt|`

(`SaltedMerkle.twoMessageHiding`). Through `VectorCommitment.TwoMessageHiding.simulationHidingWith`
it is simulation hiding at the same error (`VectorCommitment.SimulationHiding`), with the
simulator `VectorCommitment.fillSimulator`: it commits honestly to the opened values, with
`default` at every hidden position, and opens the chosen positions.

The simulator makes one oracle query per leaf and per internal node, `2 * 2 ^ d - 1` in all
(`SaltedMerkle.makesAtMostQueries_fillSimulator`). `VectorCommitment.SimulationHiding` bounds a
simulator's oracle queries and not its computation; this file bounds the simulator's oracle queries
and nothing else about its running time.

## Proof

The two worlds commit to the two chosen messages `m₀` and `m₁`, which agree on the opened
positions. The hybrids replace the hidden positions of `m₀` by those of `m₁` one at a time, in a
fixed order; exactly `2 ^ d - q` positions are hidden. Two consecutive hybrids differ only in the
message at one hidden leaf, whose salt is in neither the commitment nor the opening. The label of
that leaf is read as a derivation of the hidden-seed game of
`VCVio.OracleComp.QueryTracking.RandomOracle.HiddenSeed`, with the salt as the secret.
`SecretEncoding.prEvent_realImpl_le_add_mul` bounds each of the two hybrids by the ideal game, in
which the label is a fresh uniform value whatever the message, so the two ideal games agree
(`SecretEncoding.reindex_ideal`). One step costs twice the number of public queries,
`t + 2 * 2 ^ d - 2`, times the chance `1 / |Salt|` that a public input encodes a leaf under a
uniform salt. The commitment's own node queries are charged because leaf and node inputs may
coincide (`MerkleTreeHashing.QueryEncoding` assumes no domain separation).

Against `VectorCommitment.fillSimulator`, the simulation advantage of an adversary is the
two-message advantage of the adversary whose second message is its message with `default` at the
hidden positions (`VectorCommitment.simulationHidingAdvantage_fillSimulator_eq`), so the bound
carries over to simulation hiding without loss.

## Comparison with Chiesa–Yogev

This is a variant of Chiesa–Yogev's Lemma 18.6.3 (the commitment and the opening proof are hiding)
with a different simulator and a different bound. Their simulator samples labels for the vertices
on the copaths of the opened leaves, and their error is a sum of root-hiding errors over those
vertices. The simulator here runs the honest commitment on filled values, and the error is charged
per hidden leaf. The opening size `q` is fixed in advance, as in Lemma 18.6.3.

## Concrete values and range

At depth `d = 20` with `|Salt| = 2 ^ 128`, an adversary making `t = 2 ^ 64` queries has advantage
at most `2 * 2 ^ 20 * (2 ^ 64 + 2 ^ 21) / 2 ^ 128`, about `2 ^ -43`, at every opening size. The
bound is vacuous when `2 (2 ^ d - q) (t + 2 * 2 ^ d - 2) ≥ |Salt|`. It is zero when every position
is opened.

## Main definitions

* `SaltedMerkle.hidingError`: the error `2 (2 ^ d - q) (t + 2 * 2 ^ d - 2) / |Salt|`.
* `SaltedMerkle.leafEncoding`: the label of a leaf under a salt, as a secret encoding.

## Main results

* `SaltedMerkle.twoMessageHiding`: every two-message adversary that makes at most `t` oracle queries
  and opens exactly `q` positions has advantage at most `hidingError d (Nat.card Salt) q t`.
* `SaltedMerkle.simulationHidingWith`: every adversary that makes at most `t` oracle queries and
  opens exactly `q` positions has advantage at most `hidingError d (Nat.card Salt) q t` against
  `VectorCommitment.fillSimulator`.
* `SaltedMerkle.makesAtMostQueries_fillSimulator`: the simulator makes at most `2 * 2 ^ d - 1`
  oracle queries.
* `SaltedMerkle.prEvent_mem_range_leafEncoding_le`: a uniform salt encodes a given oracle input as
  a leaf with probability at most `1 / |Salt|`.
* `SaltedMerkle.simulationHiding`: `VectorCommitment.SimulationHiding` with simulator budget
  `2 * 2 ^ d - 1` and error `hidingError d (Nat.card Salt)`.

## References

* [Chiesa–Yogev, *Building Cryptographic Proofs from Hash Functions*, Version 1.2,
  Lemma 18.6.3](https://github.com/hash-based-snargs-book/hash-based-snargs-book/blob/305fa3d9d19ee6dba135de64b3156d1760df8426/snargs-book.tex#L14234-L14288).
-/

public section

open OracleComp OracleSpec BinaryTree MerkleTreeHashing VectorCommitment
open scoped ENNReal

namespace SaltedMerkle

/-- The hiding error of the salted Merkle commitment of depth `d` with `saltCard` salts, against
adversaries that open `q` positions and make at most `t` oracle queries:
`2 (2 ^ d - q) (t + 2 * 2 ^ d - 2) / saltCard`. Each of the `2 ^ d - q` hidden positions costs
`2 (t + 2 * 2 ^ d - 2) / saltCard`: twice the public queries of a hybrid step, each of which hits
the input of the hidden leaf with probability at most `1 / saltCard`. -/
@[expose]
noncomputable def hidingError (d saltCard q t : ℕ) : ℝ≥0∞ :=
  ((2 * (2 ^ d - q) * (t + 2 * 2 ^ d - 2) : ℕ) : ℝ≥0∞) / saltCard

variable {X Y Salt Msg : Type}

/-- The label of a leaf under a salt as a secret encoding: under the salt `s`, the derivation of
the message `m` is the oracle answer at the leaf input `enc.leaf () (m, s)`. -/
@[expose]
def leafEncoding (enc : QueryEncoding X Unit Unit (Msg × Salt) Y) :
    SecretEncoding (X →ₒ Y) Salt Msg Y where
  enc s m := enc.leaf () (m, s)
  range_eq _ _ := rfl
  injective _ _ _ h := (Prod.mk.inj (enc.leaf_injective () h)).1

/-- A uniform salt encodes a given oracle input as a leaf with probability at most `1 / |Salt|`:
the input determines the salt. -/
theorem prEvent_mem_range_leafEncoding_le [SampleableType Salt]
    (enc : QueryEncoding X Unit Unit (Msg × Salt) Y) (x : X) :
    Pr{let s ← $ᵗ Salt}[x ∈ Set.range ((leafEncoding enc).enc s)] ≤
      (Nat.card Salt : ℝ≥0∞)⁻¹ := by
  by_cases h : ∃ m s₀, enc.leaf () (m, s₀) = x
  · obtain ⟨m, s₀, rfl⟩ := h
    refine (prEvent_mono _ _ _ fun s hs ↦ ?_).trans
      (SampleableType.prEvent_uniformSample_eq_singleton_natCard s₀).le
    obtain ⟨m', hm'⟩ := hs
    exact (Prod.mk.inj (enc.leaf_injective () hm')).2
  · rw [(SampleableType.prEvent_uniformSample_eq_zero_iff _).2 fun s ⟨m, hm⟩ ↦ h ⟨m, s, hm⟩]
    exact zero_le

/-- The simulator makes one oracle query per leaf and one per internal node. -/
theorem makesAtMostQueries_fillSimulator [DecidableEq X] [DecidableEq Y] [SampleableType Salt]
    [Inhabited Msg] (enc : QueryEncoding X Unit Unit (Msg × Salt) Y) (d : ℕ) :
    (scheme enc d).toVectorCommitment.fillSimulator.MakesAtMostQueries (2 * 2 ^ d - 1) := by
  intro Q ans
  have htree (msg : Fin (2 ^ d) → Msg) (γ : Fin (2 ^ d) → Salt) :
      IsQueryBoundP (commitTree enc d msg γ) (fun _ ↦ True) (2 * 2 ^ d - 1) := by
    simp only [commitTree, bind_pure_comp, isQueryBoundP_map_iff]
    refine (AddressedMerkleTree.isQueryBoundP_buildMerkleTreeAddressedM _ _ (leafBudget := 1)
      (nodeBudget := 1) (fun _ ↦ by simp) (fun _ _ _ ↦ by simp)).mono ?_
    rw [Skeleton.leafCount_perfect]
    omega
  simp only [fillSimulator, DetVectorCommitment.toVectorCommitment, scheme, bind_assoc]
  refine isQueryBoundP_bind_le (n := 0) (m := 2 * 2 ^ d - 1)
    (IsQueryBoundP.liftComp_subSpec (p := fun _ ↦ False) (fun _ ↦ by simp [SubSpec.onQuery])
      (isQueryBoundP_false _ 0)) (fun γ _ ↦ isQueryBoundP_bind_le (m := 0)
      (IsQueryBoundP.liftComp_subSpec (p := fun _ ↦ True) (fun _ ↦ by simp [SubSpec.onQuery])
        (htree _ γ)) (fun _ _ ↦ by simp) le_rfl) (by omega)

/-! ## The hybrid games in the random oracle model -/

/-- A choice of the adversary `A`: a message, the positions to open and a state. -/
private abbrev Choice {d : ℕ} (A : SimulationHidingAdversary X Y Msg Y (Pf Y Salt d) (2 ^ d)) :
    Type :=
  (Fin (2 ^ d) → Msg) × Finset (Fin (2 ^ d)) × A.State

/-- The adversary that commits to `f c` instead of the message of its choice `c`. -/
private def mapChoose {d : ℕ} (A : SimulationHidingAdversary X Y Msg Y (Pf Y Salt d) (2 ^ d))
    (f : Choice A → Fin (2 ^ d) → Msg) :
    SimulationHidingAdversary X Y Msg Y (Pf Y Salt d) (2 ^ d) where
  State := A.State
  choose := (fun c ↦ (f c, c.2.1, c.2.2)) <$> A.choose
  distinguish := A.distinguish

/-- The commitment to `msg` with salts `γ` and the opening of `Q`. -/
private def romMid (enc : QueryEncoding X Unit Unit (Msg × Salt) Y) (d : ℕ)
    (msg : Fin (2 ^ d) → Msg) (Q : Finset (Fin (2 ^ d))) (γ : Fin (2 ^ d) → Salt) :
    OracleComp (unifSpec + (X →ₒ Y)) (Y × Pf Y Salt d) := do
  let z ← liftComp (commitTree enc d msg γ) (unifSpec + (X →ₒ Y))
  return (z.1, opening d Q z.2)

private theorem simulationHidingRealExperiment_mapChoose [DecidableEq X] [DecidableEq Y]
    [SampleableType Salt] (enc : QueryEncoding X Unit Unit (Msg × Salt) Y) (d : ℕ)
    (A : SimulationHidingAdversary X Y Msg Y (Pf Y Salt d) (2 ^ d))
    (f : Choice A → Fin (2 ^ d) → Msg) :
    (scheme enc d).toVectorCommitment.simulationHidingRealExperiment (mapChoose A f) =
      A.choose >>= fun c ↦ liftM ($ᵗ (Fin (2 ^ d) → Salt)) >>= fun γ ↦
        romMid enc d (f c) c.2.1 γ >>= fun y ↦ A.distinguish c.2.2 y.1 y.2 := by
  simp [simulationHidingRealExperiment, mapChoose, scheme, romMid,
    DetVectorCommitment.toVectorCommitment]

/-- The probability that the real world of `mapChoose A f` returns `true` depends on `f` only at
the choices `A` can make. -/
private theorem rom_mapChoose_congr [DecidableEq X] [DecidableEq Y] [SampleableType Y]
    [SampleableType Salt] (enc : QueryEncoding X Unit Unit (Msg × Salt) Y) (d : ℕ)
    (A : SimulationHidingAdversary X Y Msg Y (Pf Y Salt d) (2 ^ d))
    (f g : Choice A → Fin (2 ^ d) → Msg) (h : ∀ c ∈ support A.choose, f c = g c) :
    (ProbCompRuntime.rom (X →ₒ Y)).evalDist
        ((scheme enc d).toVectorCommitment.simulationHidingRealExperiment (mapChoose A f))
        {true} =
      (ProbCompRuntime.rom (X →ₒ Y)).evalDist
        ((scheme enc d).toVectorCommitment.simulationHidingRealExperiment (mapChoose A g))
        {true} := by
  rw [ProbCompRuntime.rom_evalDist_singleton, ProbCompRuntime.rom_evalDist_singleton,
    simulationHidingRealExperiment_mapChoose, simulationHidingRealExperiment_mapChoose,
    simulateQ_bind, simulateQ_bind, StateT.run_bind, StateT.run_bind]
  refine EvalDistEq.prEvent_eq (EvalDistEq.bind_congr_of_support _ fun z hz ↦ ?_) _
  have hc : z.1 ∈ support A.choose :=
    support_simulateQ_run'_subset (X →ₒ Y).romImpl A.choose ∅ (by
      rw [StateT.run'_eq, support_map]
      exact ⟨z, hz, rfl⟩)
  rw [h z.1 hc]

/-! ## Moving the salt of one leaf to the front -/

/-- The salts `γ` with the salt at `j` replaced by `s`, if `j` is given. -/
private def withSalt {d : ℕ} (j : Option (Fin (2 ^ d))) (γ : Fin (2 ^ d) → Salt) (s : Salt) :
    Fin (2 ^ d) → Salt :=
  match j with
  | some j => Function.update γ j s
  | none => γ

/-- A uniform salt written into a uniform salt vector, at a position chosen by a preceding
computation, leaves every event of the random-oracle run unchanged. -/
private theorem prEvent_withSalt [DecidableEq X] [SampleableType Y] [SampleableType Salt]
    {d : ℕ} {α β : Type} (oa : OracleComp (unifSpec + (X →ₒ Y)) α)
    (J : α → Option (Fin (2 ^ d)))
    (g : α → (Fin (2 ^ d) → Salt) → OracleComp (unifSpec + (X →ₒ Y)) β)
    (P : β × (X →ₒ Y).QueryCache → Prop) :
    Pr{let s ← $ᵗ Salt; let z ← (simulateQ (X →ₒ Y).romImpl (oa >>= fun c ↦
        liftM ($ᵗ (Fin (2 ^ d) → Salt)) >>= fun γ ↦ g c (withSalt (J c) γ s))).run ∅}[P z] =
      Pr{let z ← (simulateQ (X →ₒ Y).romImpl (oa >>= fun c ↦
        liftM ($ᵗ (Fin (2 ^ d) → Salt)) >>= g c)).run ∅}[P z] := by
  have key : (($ᵗ Salt : ProbComp Salt) >>= fun s ↦ (simulateQ (X →ₒ Y).romImpl (oa >>= fun c ↦
      liftM ($ᵗ (Fin (2 ^ d) → Salt)) >>= fun γ ↦ g c (withSalt (J c) γ s))).run ∅) =ᵈ
      (simulateQ (X →ₒ Y).romImpl (oa >>= fun c ↦
        liftM ($ᵗ (Fin (2 ^ d) → Salt)) >>= g c)).run ∅ := by
    simp only [simulateQ_bind, StateT.run_bind, simulateQ_romImpl_liftM_run, bind_map_left]
    refine (EvalDistEq.bind_bind_swap ($ᵗ Salt) ((simulateQ (X →ₒ Y).romImpl oa).run ∅) _).trans
      (EvalDistEq.bind_congr_of_support ((simulateQ (X →ₒ Y).romImpl oa).run ∅) fun z _ ↦ ?_)
    cases J z.1 with
    | none =>
      simp only [withSalt]
      exact EvalDistEq.bind_const ($ᵗ Salt) _
    | some j =>
      simp only [withSalt]
      let : MeasurableSpace Salt := ⊤
      let : MeasurableSpace (β × (X →ₒ Y).QueryCache) := ⊤
      exact EvalDistEq.of_evalDist_eq (evalDist_bind_bind_update_dependent
        (m := OracleComp unifSpec) (R := fun _ ↦ Salt) j ($ᵗ Salt) ($ᵗ (Fin (2 ^ d) → Salt))
        SampleableType.evalDist_uniformSample SampleableType.evalDist_uniformSample
        fun γ ↦ (simulateQ (X →ₒ Y).romImpl (g z.1 γ)).run z.2)
  simpa only [map_bind] using key.prEvent_eq P

/-! ## The hybrid step in the hidden-seed game -/

/-- The label of the leaf `i` of the tree of `msg` with salts `γ`: a derivation at the leaf `j`,
a public query at every other leaf. -/
private def derLeaf (enc : QueryEncoding X Unit Unit (Msg × Salt) Y) (d : ℕ)
    (msg : Fin (2 ^ d) → Msg) (j : Option (Fin (2 ^ d))) (γ : Fin (2 ^ d) → Salt)
    (i : SkeletonLeafIndex (Skeleton.perfect d)) :
    OracleComp ((X →ₒ Y).withDerivations Msg Y) Y :=
  if j = some ((SkeletonLeafIndex.perfectEquiv d).symm i) then
    liftM (((X →ₒ Y).withDerivations Msg Y).query
      (.inr (msg ((SkeletonLeafIndex.perfectEquiv d).symm i))))
  else liftM (((X →ₒ Y).withDerivations Msg Y).query (.inl (.inr (enc.leaf ()
    (msg ((SkeletonLeafIndex.perfectEquiv d).symm i),
      γ ((SkeletonLeafIndex.perfectEquiv d).symm i))))))

/-- The tree of `msg` with salts `γ`, the label of the leaf `j` read as a derivation and every other
label as a public query. -/
private def derTree (enc : QueryEncoding X Unit Unit (Msg × Salt) Y) (d : ℕ)
    (msg : Fin (2 ^ d) → Msg) (j : Option (Fin (2 ^ d))) (γ : Fin (2 ^ d) → Salt) :
    OracleComp ((X →ₒ Y).withDerivations Msg Y) (FullData Y (Skeleton.perfect d)) :=
  AddressedMerkleTree.buildMerkleTreeAddressedM (s := Skeleton.perfect d)
    (derLeaf enc d msg j γ)
    (fun _ a b ↦ (liftM (((X →ₒ Y).withDerivations Msg Y).query
      (.inl (.inr (enc.node () (a, b))))) : OracleComp ((X →ₒ Y).withDerivations Msg Y) Y))

/-- The commitment to `msg` and the opening of `Q`, with the label of the leaf `j` read as a
derivation. The salt at `j` in the trapdoor is a placeholder; an opening of `Q ∌ j` does not read
it. -/
private def derMid [SampleableType Salt] (enc : QueryEncoding X Unit Unit (Msg × Salt) Y)
    (d : ℕ) (msg : Fin (2 ^ d) → Msg) (Q : Finset (Fin (2 ^ d))) (j : Option (Fin (2 ^ d))) :
    OracleComp ((X →ₒ Y).withDerivations Msg Y) (Y × Pf Y Salt d) := do
  let γ ← simulateQ ((X →ₒ Y).withDerivationsLift Msg Y)
    (liftM ($ᵗ (Fin (2 ^ d) → Salt)) : OracleComp (unifSpec + (X →ₒ Y)) _)
  let t ← derTree enc d msg j γ
  return (t.getRootValue, opening d Q (fun i ↦ some (γ i), t.map some))

/-- The real world of `mapChoose A f` with the label of the leaf `J c` read as a derivation. -/
private def derProg [SampleableType Salt] (enc : QueryEncoding X Unit Unit (Msg × Salt) Y)
    (d : ℕ) (A : SimulationHidingAdversary X Y Msg Y (Pf Y Salt d) (2 ^ d))
    (f : Choice A → Fin (2 ^ d) → Msg) (J : Choice A → Option (Fin (2 ^ d))) :
    OracleComp ((X →ₒ Y).withDerivations Msg Y) Bool :=
  simulateQ ((X →ₒ Y).withDerivationsLift Msg Y) A.choose >>= fun c ↦
    derMid enc d (f c) c.2.1 (J c) >>= fun y ↦
      simulateQ ((X →ₒ Y).withDerivationsLift Msg Y) (A.distinguish c.2.2 y.1 y.2)

/-- The query of `X →ₒ Y` lifted into `unifSpec + (X →ₒ Y)` is the query of the right summand. -/
private theorem liftM_query_eq (x : X) :
    (liftM ((X →ₒ Y).query x) : OracleComp (unifSpec + (X →ₒ Y)) Y) =
      liftM ((unifSpec + (X →ₒ Y)).query (.inr x)) :=
  rfl

/-- Answering the derivation through the salt `s` commits with the salt `s` at `j`. -/
private theorem simulateQ_deriveImpl_derMid [SampleableType Salt]
    (enc : QueryEncoding X Unit Unit (Msg × Salt) Y) (d : ℕ) (s : Salt)
    (msg : Fin (2 ^ d) → Msg) (Q : Finset (Fin (2 ^ d))) (j : Option (Fin (2 ^ d)))
    (hj : ∀ i, j = some i → i ∉ Q) :
    simulateQ ((leafEncoding enc).deriveImpl s) (derMid enc d msg Q j) =
      liftM ($ᵗ (Fin (2 ^ d) → Salt)) >>= fun γ ↦ romMid enc d msg Q (withSalt j γ s) := by
  simp only [derMid, romMid, simulateQ_bind,
    SecretEncoding.simulateQ_deriveImpl_withDerivationsLift]
  refine bind_congr fun γ ↦ ?_
  rw [derTree, AddressedMerkleTree.simulateQ_buildMerkleTreeAddressedM_with, commitTree,
    liftComp_bind, liftComp_def, AddressedMerkleTree.simulateQ_buildMerkleTreeAddressedM_with,
    bind_assoc]
  have hleaf : (fun i ↦ simulateQ ((leafEncoding enc).deriveImpl s) (derLeaf enc d msg j γ i)) =
      fun i ↦ simulateQ (r := OracleComp (unifSpec + (X →ₒ Y)))
        ⟨fun t ↦ liftM ((X →ₒ Y).query t)⟩
        (liftM ((X →ₒ Y).query (enc.leaf ()
          (msg ((SkeletonLeafIndex.perfectEquiv d).symm i),
            withSalt j γ s ((SkeletonLeafIndex.perfectEquiv d).symm i))))) := by
    funext i
    rcases j with _ | j
    · simp [derLeaf, withSalt, liftM_query_eq]
    · by_cases hi : j = (SkeletonLeafIndex.perfectEquiv d).symm i
      · subst hi
        simp only [derLeaf, withSalt, ite_true]
        rw [Function.update_self]
        simp [liftM_query_eq, leafEncoding]
      · simp only [derLeaf, withSalt, Option.some.injEq, hi, ite_false]
        rw [Function.update_of_ne (Ne.symm hi)]
        simp [liftM_query_eq]
  have hnode : (fun (_ : SkeletonInternalIndex (Skeleton.perfect d)) (a b : Y) ↦
      simulateQ ((leafEncoding enc).deriveImpl s)
        (liftM (((X →ₒ Y).withDerivations Msg Y).query (.inl (.inr (enc.node () (a, b))))) :
          OracleComp ((X →ₒ Y).withDerivations Msg Y) Y)) =
      fun _ a b ↦ simulateQ (r := OracleComp (unifSpec + (X →ₒ Y)))
        ⟨fun t ↦ liftM ((X →ₒ Y).query t)⟩ (liftM ((X →ₒ Y).query (enc.node () (a, b)))) := by
    funext _ a b
    simp [liftM_query_eq]
  rw [hleaf, hnode]
  refine bind_congr fun T ↦ ?_
  simp only [simulateQ_pure]
  congr 2
  refine opening_congr_salts Q _ fun i hi ↦ congrArg some ?_
  rcases j with _ | j
  · rfl
  · exact (Function.update_of_ne (fun h ↦ hj i (congrArg some h.symm) hi) _ _).symm

private theorem simulateQ_deriveImpl_derProg [SampleableType Salt]
    (enc : QueryEncoding X Unit Unit (Msg × Salt) Y) (d : ℕ) (s : Salt)
    (A : SimulationHidingAdversary X Y Msg Y (Pf Y Salt d) (2 ^ d))
    (f : Choice A → Fin (2 ^ d) → Msg) (J : Choice A → Option (Fin (2 ^ d)))
    (hJ : ∀ c i, J c = some i → i ∉ c.2.1) :
    simulateQ ((leafEncoding enc).deriveImpl s) (derProg enc d A f J) =
      A.choose >>= fun c ↦ liftM ($ᵗ (Fin (2 ^ d) → Salt)) >>= fun γ ↦
        romMid enc d (f c) c.2.1 (withSalt (J c) γ s) >>= fun y ↦
          A.distinguish c.2.2 y.1 y.2 := by
  simp only [derProg, simulateQ_bind, SecretEncoding.simulateQ_deriveImpl_withDerivationsLift]
  refine bind_congr fun c ↦ ?_
  rw [simulateQ_deriveImpl_derMid enc d s _ _ _ (hJ c), bind_assoc]

/-- The real hidden-seed game of `derProg` is the real world of `mapChoose A f`. -/
private theorem prEvent_realImpl_derProg [DecidableEq X] [DecidableEq Y] [SampleableType Y]
    [SampleableType Salt] (enc : QueryEncoding X Unit Unit (Msg × Salt) Y) (d : ℕ)
    (A : SimulationHidingAdversary X Y Msg Y (Pf Y Salt d) (2 ^ d))
    (f : Choice A → Fin (2 ^ d) → Msg) (J : Choice A → Option (Fin (2 ^ d)))
    (hJ : ∀ c i, J c = some i → i ∉ c.2.1) :
    Pr{let s ← $ᵗ Salt
       let z ← (simulateQ ((leafEncoding enc).realImpl s) (derProg enc d A f J)).run ∅}[
        z.1 = true] =
      (ProbCompRuntime.rom (X →ₒ Y)).evalDist
        ((scheme enc d).toVectorCommitment.simulationHidingRealExperiment (mapChoose A f))
        {true} := by
  rw [ProbCompRuntime.rom_evalDist_singleton, simulationHidingRealExperiment_mapChoose]
  simp only [SecretEncoding.realImpl, QueryImpl.simulateQ_compose,
    simulateQ_deriveImpl_derProg enc d _ A f J hJ]
  have h := prEvent_withSalt A.choose J
    (fun c γ ↦ romMid enc d (f c) c.2.1 γ >>= fun y ↦ A.distinguish c.2.2 y.1 y.2)
    (fun z ↦ z.1 = true)
  simpa only [bind_assoc] using h

/-- Renaming the one derivation of `derMid` from `msg₀ j` to `msg₁ j` turns it into the `derMid`
of `msg₁`, when the two messages agree off `j`. -/
private theorem simulateQ_reindexQueries_derMid [SampleableType Salt]
    (enc : QueryEncoding X Unit Unit (Msg × Salt) Y) (d : ℕ) (e : Msg ≃ Msg)
    (msg₀ msg₁ : Fin (2 ^ d) → Msg) (Q : Finset (Fin (2 ^ d))) (j : Fin (2 ^ d))
    (hj : msg₁ j = e (msg₀ j)) (hne : ∀ i, i ≠ j → msg₀ i = msg₁ i) :
    simulateQ (SecretEncoding.reindexQueries (X →ₒ Y) e (R := Y)) (derMid enc d msg₀ Q (some j)) =
      derMid enc d msg₁ Q (some j) := by
  simp only [derMid, simulateQ_bind, SecretEncoding.simulateQ_reindexQueries_withDerivationsLift]
  refine bind_congr fun γ ↦ ?_
  rw [derTree, AddressedMerkleTree.simulateQ_buildMerkleTreeAddressedM_with, derTree]
  simp only [simulateQ_pure]
  congr 2
  funext i
  simp only [derLeaf]
  by_cases hi : j = (SkeletonLeafIndex.perfectEquiv d).symm i
  · subst hi
    simp only [ite_true]
    rw [hj]
    simp [SecretEncoding.reindexQueries_apply]
  · simp only [Option.some.injEq, hi, ite_false]
    rw [hne _ (Ne.symm hi)]
    simp [SecretEncoding.reindexQueries_apply]

/-- The ideal hidden-seed game gives the same output law to the two worlds of a hybrid step: the
derivation is a fresh uniform value whatever its input. -/
private theorem map_fst_run_idealImpl_derProg [SampleableType Y] [SampleableType Salt]
    [DecidableEq X] [DecidableEq Msg] (enc : QueryEncoding X Unit Unit (Msg × Salt) Y) (d : ℕ)
    (A : SimulationHidingAdversary X Y Msg Y (Pf Y Salt d) (2 ^ d))
    (f₀ f₁ : Choice A → Fin (2 ^ d) → Msg) (J : Choice A → Option (Fin (2 ^ d)))
    (hf : ∀ c i, J c ≠ some i → f₀ c i = f₁ c i) :
    Prod.fst <$> (simulateQ (SecretEncoding.idealImpl (X →ₒ Y) Msg Y)
        (derProg enc d A f₀ J)).run (∅, ∅) =
      Prod.fst <$> (simulateQ (SecretEncoding.idealImpl (X →ₒ Y) Msg Y)
        (derProg enc d A f₁ J)).run (∅, ∅) := by
  simp only [derProg]
  rw [simulateQ_bind, StateT.run_bind, SecretEncoding.run_simulateQ_idealImpl_withDerivationsLift,
    bind_map_left, map_bind, simulateQ_bind, StateT.run_bind,
    SecretEncoding.run_simulateQ_idealImpl_withDerivationsLift, bind_map_left, map_bind]
  refine bind_congr fun z ↦ ?_
  obtain ⟨c, C⟩ := z
  dsimp only
  rcases hJ : J c with _ | j
  · have : f₀ c = f₁ c := funext fun i ↦ hf _ i (by simp [hJ])
    rw [this]
  · let e : Msg ≃ Msg := Equiv.swap (f₀ c j) (f₁ c j)
    have hK : simulateQ (SecretEncoding.reindexQueries (X →ₒ Y) e (R := Y))
        (derMid enc d (f₀ c) c.2.1 (some j) >>= fun y ↦
          simulateQ ((X →ₒ Y).withDerivationsLift Msg Y) (A.distinguish c.2.2 y.1 y.2)) =
        derMid enc d (f₁ c) c.2.1 (some j) >>= fun y ↦
          simulateQ ((X →ₒ Y).withDerivationsLift Msg Y) (A.distinguish c.2.2 y.1 y.2) := by
      rw [simulateQ_bind, simulateQ_reindexQueries_derMid enc d e _ _ _ j
        (Equiv.swap_apply_left _ _).symm fun i hi ↦ hf _ i (by simp [hJ, Ne.symm hi])]
      simp only [SecretEncoding.simulateQ_reindexQueries_withDerivationsLift]
    have hstate : SecretEncoding.reindexState (X →ₒ Y) e ((C, ∅) : SecretEncoding.SplitCache
        (X →ₒ Y) Msg Y) = (C, ∅) :=
      Prod.ext rfl (QueryCache.ext fun _ ↦ by simp [SecretEncoding.reindexState])
    have h := SecretEncoding.reindex_ideal (X →ₒ Y) e
      (derMid enc d (f₀ c) c.2.1 (some j) >>= fun y ↦
        simulateQ ((X →ₒ Y).withDerivationsLift Msg Y) (A.distinguish c.2.2 y.1 y.2)) (C, ∅)
    rw [hK, hstate] at h
    rw [← h, Functor.map_map]
    rfl

/-- The derivation program of a hybrid step makes at most `t + 2 * 2 ^ d - 2` public queries: the
adversary's `t`, one per leaf other than the derived one, and one per internal node. -/
private theorem isQueryBoundP_derProg [Nonempty Y] [SampleableType Salt]
    (enc : QueryEncoding X Unit Unit (Msg × Salt) Y) (d : ℕ)
    (A : SimulationHidingAdversary X Y Msg Y (Pf Y Salt d) (2 ^ d)) {t : ℕ}
    (ht : A.MakesAtMostQueries t) (f : Choice A → Fin (2 ^ d) → Msg)
    (J : Choice A → Option (Fin (2 ^ d))) (hJ : ∀ c ∈ support A.choose, (J c).isSome) :
    IsQueryBoundP (derProg enc d A f J) (fun q ↦ (X →ₒ Y).isPublicQuery Msg Y q = true)
      (t + 2 * 2 ^ d - 2) := by
  have hlift {α : Type} {oa : OracleComp (unifSpec + (X →ₒ Y)) α} {n : ℕ}
      {p : (unifSpec + (X →ₒ Y)).Domain → Prop} [DecidablePred p] (hp : ∀ x, p (.inr x))
      (h : IsQueryBoundP oa p n) :
      IsQueryBoundP (simulateQ ((X →ₒ Y).withDerivationsLift Msg Y) oa)
        (fun q ↦ (X →ₒ Y).isPublicQuery Msg Y q = true) n := by
    have h' := h.simulateQ_of_step_le (impl := (X →ₒ Y).withDerivationsLift Msg Y)
      (q := fun q ↦ (X →ₒ Y).isPublicQuery Msg Y q = true)
      (cost := 1) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rwa [mul_one] at h'
    · rcases t with n | x <;> simp [OracleSpec.withDerivationsLift_apply]
    · rcases t with n | x
      · simp [OracleSpec.withDerivationsLift_apply, OracleSpec.isPublicQuery]
      · exact absurd (hp x) ht
  have htree (j : Fin (2 ^ d)) (msg : Fin (2 ^ d) → Msg) (γ : Fin (2 ^ d) → Salt) :
      IsQueryBoundP (derTree enc d msg (some j) γ)
        (fun q ↦ (X →ₒ Y).isPublicQuery Msg Y q = true) (2 * 2 ^ d - 2) := by
    unfold derTree
    refine (AddressedMerkleTree.isQueryBoundP_buildMerkleTreeAddressedM_of_ne _ _
      (SkeletonLeafIndex.perfectEquiv d j) (leafBudget := 1) (jBudget := 0) (nodeBudget := 1)
      (fun i hi ↦ ?_) (by simp [derLeaf, OracleSpec.isPublicQuery]) (fun _ _ _ ↦ by simp)).mono ?_
    · have hne : ¬ some j = some ((SkeletonLeafIndex.perfectEquiv d).symm i) := fun h ↦
        hi (by rw [Option.some.inj h, Equiv.apply_symm_apply])
      simp [derLeaf, hne]
    · rw [Skeleton.leafCount_perfect]
      omega
  have hmid : ∀ c ∈ support (simulateQ ((X →ₒ Y).withDerivationsLift Msg Y) A.choose),
      IsQueryBoundP (derMid enc d (f c) c.2.1 (J c))
        (fun q ↦ (X →ₒ Y).isPublicQuery Msg Y q = true) (2 * 2 ^ d - 2) := by
    intro c hc
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 (hJ c (support_simulateQ_subset _ _ hc))
    rw [hj]
    unfold derMid
    refine isQueryBoundP_bind_le (n := 0) (m := 2 * 2 ^ d - 2)
      (hlift (fun _ ↦ rfl) (isQueryBoundP_liftM_isRight _)) (fun γ _ ↦
        isQueryBoundP_bind_le (m := 0) (htree j _ γ) (fun _ _ ↦ isQueryBoundP_pure _ _ 0)
          (Nat.add_zero _).le)
      (by omega)
  have h2 := Nat.one_le_two_pow (n := d)
  refine (IsQueryBoundP.bind_bind_of_forall (n := t) (m := 2 * 2 ^ d - 2) (fun y ↦ ?_)
    hmid).mono (by omega)
  have h := hlift (fun _ ↦ rfl) (ht y.1 y.2)
  rw [simulateQ_bind] at h
  convert h using 2

/-- **The hybrid step.** If two message maps differ at most at one position `J c`, hidden from
the opening, then the real worlds committing to them are `2 (t + 2 * 2 ^ d - 2) / |Salt|`-close
for an adversary making at most `t` oracle queries. -/
private theorem absDiff_mapChoose_le [DecidableEq X] [DecidableEq Y] [SampleableType Y]
    [SampleableType Salt] (enc : QueryEncoding X Unit Unit (Msg × Salt) Y) (d : ℕ)
    (A : SimulationHidingAdversary X Y Msg Y (Pf Y Salt d) (2 ^ d)) {t : ℕ}
    (ht : A.MakesAtMostQueries t) (f₀ f₁ : Choice A → Fin (2 ^ d) → Msg)
    (J : Choice A → Option (Fin (2 ^ d))) (hJQ : ∀ c i, J c = some i → i ∉ c.2.1)
    (hJ : ∀ c ∈ support A.choose, (J c).isSome)
    (hf : ∀ c i, J c ≠ some i → f₀ c i = f₁ c i) :
    ENNReal.absDiff
        ((ProbCompRuntime.rom (X →ₒ Y)).evalDist
          ((scheme enc d).toVectorCommitment.simulationHidingRealExperiment (mapChoose A f₀))
          {true})
        ((ProbCompRuntime.rom (X →ₒ Y)).evalDist
          ((scheme enc d).toVectorCommitment.simulationHidingRealExperiment (mapChoose A f₁))
          {true}) ≤
      2 * (((t + 2 * 2 ^ d - 2 : ℕ) : ℝ≥0∞) * (Nat.card Salt : ℝ≥0∞)⁻¹) := by
  classical
  have hε := prEvent_mem_range_leafEncoding_le (Salt := Salt) enc
  have hw (f : Choice A → Fin (2 ^ d) → Msg) :
      ENNReal.absDiff
        ((ProbCompRuntime.rom (X →ₒ Y)).evalDist
          ((scheme enc d).toVectorCommitment.simulationHidingRealExperiment (mapChoose A f))
          {true})
        (Pr{let z ← (simulateQ (SecretEncoding.idealImpl (X →ₒ Y) Msg Y)
          (derProg enc d A f J)).run (∅, ∅)}[z.1 = true]) ≤
        ((t + 2 * 2 ^ d - 2 : ℕ) : ℝ≥0∞) * (Nat.card Salt : ℝ≥0∞)⁻¹ := by
    have hb := isQueryBoundP_derProg enc d A ht f J hJ
    rw [← prEvent_realImpl_derProg enc d A f J hJQ]
    have key := absDiff_prEvent_le_of_le_add
      (($ᵗ Salt : ProbComp Salt) >>= fun s ↦
        (simulateQ ((leafEncoding enc).realImpl s) (derProg enc d A f J)).run ∅)
      ((simulateQ (SecretEncoding.idealImpl (X →ₒ Y) Msg Y) (derProg enc d A f J)).run (∅, ∅))
      (fun z ↦ z.1 = true) (fun z ↦ z.1 = true)
      (by rw [prEvent_true_eq_one, prEvent_true_eq_one])
      (by
        simpa only [map_bind, OracleComp.prEvent_bind_const] using
          (leafEncoding enc).prEvent_realImpl_le_add_mul hε (fun _ _ ↦ rfl) hb
            fun _ z ↦ z.1 = true)
      (by
        simpa only [map_bind, OracleComp.prEvent_bind_const] using
          (leafEncoding enc).prEvent_realImpl_le_add_mul hε (fun _ _ ↦ rfl) hb
            fun _ z ↦ ¬ z.1 = true)
    simpa only [map_bind] using key
  have hI : Pr{let z ← (simulateQ (SecretEncoding.idealImpl (X →ₒ Y) Msg Y)
        (derProg enc d A f₀ J)).run (∅, ∅)}[z.1 = true] =
      Pr{let z ← (simulateQ (SecretEncoding.idealImpl (X →ₒ Y) Msg Y)
        (derProg enc d A f₁ J)).run (∅, ∅)}[z.1 = true] := by
    have h := congrArg (fun M ↦ Pr{let b ← M}[b = true])
      (map_fst_run_idealImpl_derProg enc d A f₀ f₁ J hf)
    simpa only [prEvent_norm] using h
  calc _ ≤ _ := ENNReal.absDiff_triangle _ (Pr{let z ← (simulateQ
        (SecretEncoding.idealImpl (X →ₒ Y) Msg Y) (derProg enc d A f₀ J)).run (∅, ∅)}[
          z.1 = true]) _
    _ ≤ ((t + 2 * 2 ^ d - 2 : ℕ) : ℝ≥0∞) * (Nat.card Salt : ℝ≥0∞)⁻¹ +
        ((t + 2 * 2 ^ d - 2 : ℕ) : ℝ≥0∞) * (Nat.card Salt : ℝ≥0∞)⁻¹ :=
      add_le_add (hw f₀) (by rw [hI, ENNReal.absDiff_comm]; exact hw f₁)
    _ = _ := (two_mul _).symm

/-! ## The hybrids -/

/-- The positions outside `Q`, in a fixed order. -/
private noncomputable def hidden {d : ℕ} (Q : Finset (Fin (2 ^ d))) : List (Fin (2 ^ d)) :=
  (Finset.univ \ Q).toList

/-- The `k`-th hybrid: the message `m₀` with its first `k` hidden positions taken from `m₁`. -/
private noncomputable def hyb {d : ℕ} (k : ℕ) (m₀ m₁ : Fin (2 ^ d) → Msg)
    (Q : Finset (Fin (2 ^ d))) : Fin (2 ^ d) → Msg :=
  fun i ↦ if i ∈ (hidden Q).take k then m₁ i else m₀ i

private theorem mem_hidden {d : ℕ} {Q : Finset (Fin (2 ^ d))} {i : Fin (2 ^ d)} :
    i ∈ hidden Q ↔ i ∉ Q := by
  simp [hidden]

private theorem length_hidden {d : ℕ} (Q : Finset (Fin (2 ^ d))) :
    (hidden Q).length = 2 ^ d - Q.card := by
  simp [hidden, Finset.card_univ_sdiff]

private theorem hyb_zero {d : ℕ} (m₀ m₁ : Fin (2 ^ d) → Msg) (Q : Finset (Fin (2 ^ d))) :
    hyb 0 m₀ m₁ Q = m₀ := by
  funext i
  simp [hyb]

private theorem hyb_of_length_le {d : ℕ} {k : ℕ} (m₀ m₁ : Fin (2 ^ d) → Msg)
    (Q : Finset (Fin (2 ^ d))) (hk : (hidden Q).length ≤ k) (h : ∀ i ∈ Q, m₀ i = m₁ i) :
    hyb k m₀ m₁ Q = m₁ := by
  funext i
  by_cases hi : i ∈ Q
  · simp [hyb, List.take_of_length_le hk, mem_hidden, hi, h i hi]
  · simp [hyb, List.take_of_length_le hk, mem_hidden, hi]

private theorem hyb_succ {d : ℕ} (k : ℕ) (m₀ m₁ : Fin (2 ^ d) → Msg) (Q : Finset (Fin (2 ^ d)))
    (i : Fin (2 ^ d)) (hi : (hidden Q)[k]? ≠ some i) :
    hyb k m₀ m₁ Q i = hyb (k + 1) m₀ m₁ Q i := by
  simp only [hyb, List.take_add_one, List.mem_append, Option.mem_toList, hi, or_false]

/-- The hybrids telescope: `N` steps cost `N` times the step error. -/
private theorem absDiff_hyb_le [DecidableEq X] [DecidableEq Y] [SampleableType Y]
    [SampleableType Salt] (enc : QueryEncoding X Unit Unit (Msg × Salt) Y)
    (d : ℕ) (A : SimulationHidingAdversary X Y Msg Y (Pf Y Salt d) (2 ^ d)) {t q : ℕ}
    (ht : A.MakesAtMostQueries t) (hq : A.OpensExactly q) (g₀ g₁ : Choice A → Fin (2 ^ d) → Msg)
    (N : ℕ) (hN : N ≤ 2 ^ d - q) :
    ENNReal.absDiff
        ((ProbCompRuntime.rom (X →ₒ Y)).evalDist
          ((scheme enc d).toVectorCommitment.simulationHidingRealExperiment
            (mapChoose A fun c ↦ hyb 0 (g₀ c) (g₁ c) c.2.1)) {true})
        ((ProbCompRuntime.rom (X →ₒ Y)).evalDist
          ((scheme enc d).toVectorCommitment.simulationHidingRealExperiment
            (mapChoose A fun c ↦ hyb N (g₀ c) (g₁ c) c.2.1)) {true}) ≤
      N * (2 * (((t + 2 * 2 ^ d - 2 : ℕ) : ℝ≥0∞) * (Nat.card Salt : ℝ≥0∞)⁻¹)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    refine (ENNReal.absDiff_triangle _ ((ProbCompRuntime.rom (X →ₒ Y)).evalDist
      ((scheme enc d).toVectorCommitment.simulationHidingRealExperiment
        (mapChoose A fun c ↦ hyb N (g₀ c) (g₁ c) c.2.1)) {true}) _).trans ?_
    rw [Nat.cast_succ, add_mul, one_mul]
    refine add_le_add (ih (by omega)) (absDiff_mapChoose_le enc d A ht _ _
      (fun c ↦ (hidden c.2.1)[N]?) (fun _ i hi ↦ mem_hidden.1 (List.mem_of_getElem? hi))
      (fun c hc ↦ ?_) fun c i hi ↦ hyb_succ N _ _ c.2.1 i hi)
    have hc : c.2.1.card = q := hq c hc
    simp only [isSome_getElem?, length_hidden, hc]
    omega

/-! ## Two-message hiding -/

/-- The simulation-hiding adversary that plays a two-message adversary `B`: it chooses the first
message of `B` and keeps in its state the second message, or the first again when the two differ
on the chosen positions, and whether they agree there. -/
private def pairAdv [DecidableEq Msg] {d : ℕ}
    (B : TwoMessageHidingAdversary X Y Msg Y (Pf Y Salt d) (2 ^ d)) :
    SimulationHidingAdversary X Y Msg Y (Pf Y Salt d) (2 ^ d) where
  State := B.State × (Fin (2 ^ d) → Msg) × Bool
  choose := do
    let (m₀, m₁, Q, st) ← B.choose
    let agree := decide (PartialVec.restrict m₀ Q = PartialVec.restrict m₁ Q)
    return (m₀, Q, (st, if agree then m₁ else m₀, agree))
  distinguish s cm pf := if s.2.2 then B.distinguish s.1 cm pf else return false

private theorem twoMessageHidingExperiment_false_eq [DecidableEq X] [DecidableEq Y]
    [SampleableType Salt] [DecidableEq Msg] (enc : QueryEncoding X Unit Unit (Msg × Salt) Y)
    (d : ℕ) (B : TwoMessageHidingAdversary X Y Msg Y (Pf Y Salt d) (2 ^ d)) :
    (scheme enc d).toVectorCommitment.twoMessageHidingExperiment B false =
      (scheme enc d).toVectorCommitment.simulationHidingRealExperiment
        (mapChoose (pairAdv B) fun c ↦ c.1) := by
  simp [twoMessageHidingExperiment, simulationHidingRealExperiment, mapChoose, pairAdv]

private theorem twoMessageHidingExperiment_true_eq [DecidableEq X] [DecidableEq Y]
    [SampleableType Salt] [DecidableEq Msg] (enc : QueryEncoding X Unit Unit (Msg × Salt) Y)
    (d : ℕ) (B : TwoMessageHidingAdversary X Y Msg Y (Pf Y Salt d) (2 ^ d)) :
    (scheme enc d).toVectorCommitment.twoMessageHidingExperiment B true =
      (scheme enc d).toVectorCommitment.simulationHidingRealExperiment
        (mapChoose (pairAdv B) fun c ↦ c.2.2.2.1) := by
  simp [twoMessageHidingExperiment, simulationHidingRealExperiment, mapChoose, pairAdv]

private theorem makesAtMostQueries_pairAdv [DecidableEq Msg] {d : ℕ}
    {B : TwoMessageHidingAdversary X Y Msg Y (Pf Y Salt d) (2 ^ d)} {t : ℕ}
    (h : B.MakesAtMostQueries t) : (pairAdv B).MakesAtMostQueries t := by
  intro cm pf
  simp only [pairAdv, bind_assoc, pure_bind]
  refine (h cm pf).bind_mono_right fun ⟨m₀, m₁, Q, st⟩ _ n hc ↦ ?_
  by_cases hagree : PartialVec.restrict m₀ Q = PartialVec.restrict m₁ Q <;> simp_all

private theorem opensExactly_pairAdv [DecidableEq Msg] {d : ℕ}
    {B : TwoMessageHidingAdversary X Y Msg Y (Pf Y Salt d) (2 ^ d)} {q : ℕ}
    (h : B.OpensExactly q) : (pairAdv B).OpensExactly q := by
  intro c hc
  simp only [pairAdv, bind_pure_comp, MonadAttach.support_map] at hc
  obtain ⟨c', hc', rfl⟩ := hc
  exact h c' hc'

/-- The message `pairAdv B` keeps in its state agrees with the message it chooses on the chosen
positions. -/
private theorem agree_of_mem_support_pairAdv [DecidableEq Msg] {d : ℕ}
    (B : TwoMessageHidingAdversary X Y Msg Y (Pf Y Salt d) (2 ^ d)) {c : Choice (pairAdv B)}
    (hc : c ∈ support (pairAdv B).choose) : ∀ i ∈ c.2.1, c.1 i = c.2.2.2.1 i := by
  simp only [pairAdv, bind_pure_comp, MonadAttach.support_map] at hc
  obtain ⟨⟨m₀, m₁, Q, st⟩, -, rfl⟩ := hc
  intro i hi
  by_cases h : PartialVec.restrict m₀ Q = PartialVec.restrict m₁ Q
  · simpa [h, PartialVec.restrict_apply, hi] using congrFun h i
  · simp [h]

variable [DecidableEq X] [DecidableEq Y] [SampleableType Y] [SampleableType Salt]

/-- **Two-message hiding of the salted Merkle commitment**: a two-message adversary that makes at
most `t` oracle queries and opens exactly `q` positions has advantage at most
`hidingError d (Nat.card Salt) q t`. -/
theorem twoMessageHiding [DecidableEq Msg] (enc : QueryEncoding X Unit Unit (Msg × Salt) Y)
    (d t q : ℕ) :
    (scheme enc d).toVectorCommitment.TwoMessageHiding t q (hidingError d (Nat.card Salt) q t) := by
  intro B ht hq
  have hfill : ∀ c ∈ support (pairAdv B).choose,
      c.2.2.2.1 = hyb (2 ^ d - q) c.1 c.2.2.2.1 c.2.1 := fun c hc ↦ by
    have hcq : c.2.1.card = q := opensExactly_pairAdv hq c hc
    exact (hyb_of_length_le _ _ _ (by rw [length_hidden, hcq])
      (agree_of_mem_support_pairAdv B hc)).symm
  rw [twoMessageHidingAdvantage_eq, twoMessageHidingExperiment_true_eq,
    twoMessageHidingExperiment_false_eq, ENNReal.absDiff_comm,
    rom_mapChoose_congr enc d (pairAdv B) (fun c ↦ c.2.2.2.1)
      (fun c ↦ hyb (2 ^ d - q) c.1 c.2.2.2.1 c.2.1) hfill,
    rom_mapChoose_congr enc d (pairAdv B) (fun c ↦ c.1)
      (fun c ↦ hyb 0 c.1 c.2.2.2.1 c.2.1) fun c _ ↦ (hyb_zero _ _ _).symm]
  refine (absDiff_hyb_le enc d (pairAdv B) (makesAtMostQueries_pairAdv ht)
    (opensExactly_pairAdv hq) (fun c ↦ c.1) (fun c ↦ c.2.2.2.1) (2 ^ d - q) le_rfl).trans
    (le_of_eq ?_)
  rw [hidingError, ENNReal.div_eq_inv_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
  ring

variable [Inhabited Msg]

/-- **Simulation hiding of the salted Merkle commitment** against
`VectorCommitment.fillSimulator`: an adversary that makes at most `t` oracle queries and opens
exactly `q` positions has advantage at most `hidingError d (Nat.card Salt) q t`. It follows from
`SaltedMerkle.twoMessageHiding` by `VectorCommitment.TwoMessageHiding.simulationHidingWith`. -/
theorem simulationHidingWith (enc : QueryEncoding X Unit Unit (Msg × Salt) Y) (d t q : ℕ) :
    (scheme enc d).toVectorCommitment.SimulationHidingWith
      (scheme enc d).toVectorCommitment.fillSimulator t q (hidingError d (Nat.card Salt) q t) := by
  classical
  exact (twoMessageHiding enc d t q).simulationHidingWith

/-- **Simulation hiding of the salted Merkle commitment**: the simulator
`VectorCommitment.fillSimulator` makes at most `2 * 2 ^ d - 1` oracle queries and achieves error
`hidingError d (Nat.card Salt) q t` at every opening size `q` and query budget `t`. -/
theorem simulationHiding (enc : QueryEncoding X Unit Unit (Msg × Salt) Y) (d : ℕ) :
    (scheme enc d).toVectorCommitment.SimulationHiding (2 * 2 ^ d - 1)
      (hidingError d (Nat.card Salt)) :=
  ⟨_, makesAtMostQueries_fillSimulator enc d, fun t q ↦ simulationHidingWith enc d t q⟩

end SaltedMerkle
