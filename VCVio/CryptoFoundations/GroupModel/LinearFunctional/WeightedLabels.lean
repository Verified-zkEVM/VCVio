/-
Copyright (c) 2026 zkSecurity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kobi Gurkan, Quang Dao
-/

module
public import VCVio.CryptoFoundations.GroupModel.LinearFunctional.WeightedTrace
public import VCVio.CryptoFoundations.GroupModel.LinearFunctional.Interaction
public import VCVio.OracleComp.SimSemantics.StateT.Basic
public import VCVio.OracleComp.QueryTracking.QueryBound.Simulation
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-! # Chronological execution of weighted signature queries

Hash labels and messages have independent types. A signing request combines a finite list of
bases through the same private oracle used for direct hash requests. Only the returned group
point extends the chronological transcript. The shared extractor records representations as
replies arrive. Their fixed-table law preserves these occurrences without enumerating either type.
-/

public section

open OracleComp OracleSpec GroupModel.LinearFunctional

namespace GroupModel.LinearFunctional

/-- A private oracle supplies bases shared by direct hashing and weighted signing, and the
transcript records the label of each public reply. -/
abbrev weightedLabelOracle {F I M R G : Type} [AddMonoid R] [SMul F R]
    (terms : M → List (I × F)) (hash sign : R → G) :
    QueryImpl (weightedInterfaceSpec I M G)
      (StateT (List (I ⊕ M)) (OracleComp (unifSpec + (I →ₒ R)))) :=
  indexedWeightedOracle terms hash (fun _ => sign) (fun i _ => .inl i) (fun m _ => .inr m)

/-- Randomness leaves the chronological transcript unchanged. -/
@[simp] theorem weightedLabelOracle_run_random {F I M R G : Type} [AddMonoid R] [SMul F R]
    (terms : M → List (I × F)) (hash sign : R → G) (n : ℕ) (tr : List (I ⊕ M)) :
    (weightedLabelOracle terms hash sign (.inl (.inl n))).run tr =
      (fun r => (r, tr)) <$> (unifSpec.query n : OracleComp (unifSpec + (I →ₒ R)) _) := rfl

/-- A base-hash reply contributes exactly one chronological occurrence. -/
@[simp] theorem weightedLabelOracle_run_hash {F I M R G : Type} [AddMonoid R] [SMul F R]
    (terms : M → List (I × F)) (hash sign : R → G) (i : I) (tr : List (I ⊕ M)) :
    (weightedLabelOracle terms hash sign (.inl (.inr i))).run tr =
      (fun r => (hash r, tr ++ [.inl i])) <$>
        ((I →ₒ R).query i : OracleComp (unifSpec + (I →ₒ R)) _) := rfl

/-- A weighted signing reply contributes one occurrence after all its private base lookups. -/
@[simp] theorem weightedLabelOracle_run_sign {F I M R G : Type} [AddMonoid R] [SMul F R]
    (terms : M → List (I × F)) (hash sign : R → G) (m : M) (tr : List (I ⊕ M)) :
    (weightedLabelOracle terms hash sign (.inr m)).run tr =
      (fun r => (sign r, tr ++ [.inr m])) <$>
      (liftM (weightedQuery (terms m)) : OracleComp (unifSpec + (I →ₒ R)) R) := rfl

/-- Fixed-table interpretation commutes with chronological weighted execution. -/
theorem weightedLabelOracle_table {F I M R G α : Type} [AddMonoid R] [SMul F R]
    (terms : M → List (I × F)) (table : I → R) (hash sign : R → G)
    (oa : OracleComp (weightedInterfaceSpec I M G) α) (tr : List (I ⊕ M)) :
    simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table))
      ((simulateQ (weightedLabelOracle terms hash sign) oa).run tr) =
      (simulateQ (weightedFixedOracle (hash ∘ table)
        (fun m => sign (weightedValue table (terms m)))) oa).run tr :=
  indexedWeightedOracle_table terms table hash (fun _ => sign)
    (fun i _ => .inl i) (fun m _ => .inr m) oa tr

/-- Chronological execution with the final weighted verification target retained. -/
abbrev weightedLabelTargetProgram {F I M R G α : Type} [AddMonoid R] [SMul F R]
    (terms : M → List (I × F)) (target : α → M) (hash sign : R → G)
    (oa : OracleComp (weightedInterfaceSpec I M G) α) :
    OracleComp (unifSpec + (I →ₒ R)) (α × List (I ⊕ M) × R) :=
  indexedWeightedExtractionProgram terms target hash (fun _ => sign)
    (fun i _ => .inl i) (fun m _ => .inr m) [] oa

/-- Fixed-table interpretation also retains the final verification value. -/
theorem weightedLabelTargetProgram_table {F I M R G α : Type} [AddMonoid R] [SMul F R]
    (terms : M → List (I × F)) (table : I → R) (target : α → M) (hash sign : R → G)
    (oa : OracleComp (weightedInterfaceSpec I M G) α) :
    simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table))
      (weightedLabelTargetProgram terms target hash sign oa) =
      (fun z => (z.1, z.2, weightedValue table (terms (target z.1)))) <$>
        weightedFixedRun (hash ∘ table) (fun m => sign (weightedValue table (terms m))) oa := by
  have h := indexedWeightedExtractionProgram_table (V := I ⊕ M) terms table target hash
    (fun _ => sign) (fun i _ => .inl i) (fun m _ => .inr m) [] oa
  rw [indexedWeightedTableOracle_run_eq] at h
  simpa [Function.comp_def, Sum.elim_inl_inr] using h

/-- Linear interpretations commute with the weighted list sum. -/
theorem weightedValue_map {F I R V : Type} [Semiring F]
    [AddCommMonoid R] [Module F R] [AddCommMonoid V] [Module F V]
    (f : R →ₗ[F] V) (table : I → R) (ts : List (I × F)) :
    weightedValue (fun i => f (table i)) ts = f (weightedValue table ts) := by
  simp only [weightedValue, map_list_sum, List.map_map, Function.comp_def, map_smul]

/-- Weighted evaluation of a pair table is componentwise. -/
theorem weightedValue_pair {F I : Type} [CommSemiring F] (a b : I → F) (ts : List (I × F)) :
    weightedValue (fun i => (a i, b i)) ts = (weightedValue a ts, weightedValue b ts) := by
  apply Prod.ext
  · exact (weightedValue_map (LinearMap.fst F F F) (fun i => (a i, b i)) ts).symm
  · exact (weightedValue_map (LinearMap.snd F F F) (fun i => (a i, b i)) ts).symm

/-- Weighted evaluation commutes with affine masking of scalar tables. -/
theorem weightedValue_affine {F I : Type} [CommSemiring F]
    (a b : I → F) (α : F) (ts : List (I × F)) :
    weightedValue (fun i => a i * α + b i) ts =
      weightedValue a ts * α + weightedValue b ts := by
  have h := weightedValue_map
    ((LinearMap.fst F F F).smulRight α + LinearMap.snd F F F) (fun i => (a i, b i)) ts
  simpa only [weightedValue_pair, LinearMap.add_apply, LinearMap.smulRight_apply,
    LinearMap.fst_apply, LinearMap.snd_apply, smul_eq_mul] using h

/-- A reply predicate charges public hashing and signing, and never private randomness. -/
@[expose] def weightedReplyPredicate {I M : Type} (p : I ⊕ M → Bool) :
    (ℕ ⊕ I) ⊕ M → Prop
  | .inl (.inl _) => False
  | .inl (.inr i) => p (.inl i) = true
  | .inr m => p (.inr m) = true

/-- The number of public replies matching a predicate on a supported execution is bounded
by the adversary's pathwise budget. Private base queries of a signature add no replies. -/
theorem weightedLabelRun_count_le {F I M R G α : Type} [AddMonoid R] [SMul F R]
    (terms : M → List (I × F)) (hash sign : R → G)
    (oa : OracleComp (weightedInterfaceSpec I M G) α) (p : I ⊕ M → Bool) (n : ℕ)
    [DecidablePred (weightedReplyPredicate p)] (h : IsQueryBoundP oa (weightedReplyPredicate p) n)
    (z : α × List (I ⊕ M))
    (hz : z ∈ support ((simulateQ (weightedLabelOracle terms hash sign) oa).run [])) :
    z.2.countP p ≤ n := by
  classical
  have step (q : (weightedInterfaceSpec I M G).Domain) (tr : List (I ⊕ M))
      (w : (weightedInterfaceSpec I M G).Range q × List (I ⊕ M))
      (hw : w ∈ support ((weightedLabelOracle terms hash sign q).run tr)) :
      (w.2.countP p : ℕ∞) ≤ tr.countP p + if weightedReplyPredicate p q then 1 else 0 := by
    rcases q with ((n | i) | m)
    all_goals simp only [weightedLabelOracle_run_random, weightedLabelOracle_run_hash,
      weightedLabelOracle_run_sign, support_map, Set.mem_image] at hw
    all_goals obtain ⟨r, _, rfl⟩ := hw
    · simp [weightedReplyPredicate]
    · by_cases hp : p (.inl i) <;> simp [weightedReplyPredicate, hp]
    · by_cases hp : p (.inr m) <;> simp [weightedReplyPredicate, hp]
  simpa using h.resource_le_add_of_mem_support_run_simulateQ (fun tr => (tr.countP p : ℕ∞)) step hz

/-! ## Finite covers and scalar tables -/

/-- Chronological execution uses only the public program's covered bases. -/
theorem weightedLabelOracle_covered {F I M R G α : Type} [AddMonoid R] [SMul F R]
    (terms : M → List (I × F)) (S : Finset I) (target : α → M) (hash sign : R → G)
    (oa : OracleComp (weightedInterfaceSpec I M G) α)
    (h : WeightedInterfaceCovered S terms target oa) :
    QueriesCovered S ((simulateQ (weightedLabelOracle terms hash sign) oa).run []) := by
  simpa only [bind_pure] using indexedWeighted_bind_covered S terms target hash (fun _ => sign)
    (fun i _ => Sum.inl i) (fun m _ => Sum.inr m) oa h []
    pure (fun _ _ _ => allQueriesSatisfy_pure _ _)

/-- The verification target and every chronological query use covered bases. -/
theorem weightedLabelTargetProgram_covered {F I M R G α : Type} [AddMonoid R] [SMul F R]
    (terms : M → List (I × F)) (S : Finset I) (target : α → M) (hash sign : R → G)
    (oa : OracleComp (weightedInterfaceSpec I M G) α)
    (h : WeightedInterfaceCovered S terms target oa) :
    QueriesCovered S (weightedLabelTargetProgram terms target hash sign oa) := by
  exact indexedWeightedExtractionProgram_covered (V := I ⊕ M) S terms target hash
    (fun _ => sign) (fun i _ => .inl i) (fun m _ => .inr m) [] oa h

/-- The shared lazy weighted extractor has the law of one finite table, jointly with its
output, recorded representations, and final target. The signing callback and both representation
callbacks may depend on the label or message. -/
theorem indexedWeightedExtractionProgram_evalDistEq_labelTable {F I M R G V α : Type}
    [AddMonoid R] [SMul F R] [DecidableEq I] [SampleableType R]
    (terms : M → List (I × F)) (S : Finset I) (target : α → M)
    (hash : R → G) (sign : M → R → G) (hashRep : I → R → V) (signRep : M → R → V)
    (initial : List V) (oa : OracleComp (weightedInterfaceSpec I M G) α)
    (h : WeightedInterfaceCovered S terms target oa) (fallback : R) :
    (simulateQ (I →ₒ R).romImpl
      (indexedWeightedExtractionProgram terms target hash sign hashRep signRep initial oa)).run'
        ∅ =ᵈ
      (do let table ← $ᵗ (S → R)
          let ρ := extendTable S fallback table
          let z ← weightedFixedRun (hash ∘ ρ) (fun m => sign m (weightedValue ρ (terms m))) oa
          return (z.1, initial ++ z.2.map
            (Sum.elim (fun i => hashRep i (ρ i)) (fun m => signRep m (weightedValue ρ (terms m)))),
            weightedValue ρ (terms (target z.1)))) := by
  have he := indexedWeightedExtractionProgram_evalDistEq_finite_table terms target
    hash sign hashRep signRep initial oa S fallback
    (indexedWeightedExtractionProgram_covered S terms target hash sign hashRep signRep
      initial oa h)
  simpa only [indexedWeightedTableOracle_run_eq, Functor.map_map, bind_pure_comp,
    Function.comp_def] using he

/-- Weighted evaluation of a scalar table scaled by a fixed point. -/
private theorem weightedValue_smul_right {F I G : Type} [Semiring F] [AddCommMonoid G]
    [Module F G] (ρ : I → F) (g : G) (ts : List (I × F)) :
    weightedValue (fun i => ρ i • g) ts = weightedValue ρ ts • g :=
  weightedValue_map ((LinearMap.id : F →ₗ[F] F).smulRight g) ρ ts

/-- A uniform table of points that scale a fixed generator bijectively has the same law as
the scaled uniform table of scalars, for any statistic of the extended table. -/
private theorem scalar_table_transport {F I G β : Type} [Field F] [SampleableType F]
    [AddCommGroup G] [Module F G] [SampleableType G] [DecidableEq I]
    (g : G) (hg : Function.Bijective (· • g : F → G)) (S : Finset I)
    (k : (I → G) → ProbComp β) (k' : (I → F) → ProbComp β)
    (hk : ∀ ρ : S → F, k (fun i => extendTable S 0 ρ i • g) = k' (extendTable S 0 ρ)) :
    (do let table ← $ᵗ (S → G); k (extendTable S 0 table)) =ᵈ
      (do let ρ ← $ᵗ (S → F); k' (extendTable S 0 ρ)) := by
  have hu := SampleableType.map_uniformSample_evalDistEq_of_bijective
    (Function.Bijective.piMap (fun _ : S => hg))
  have ht := hu.bind_left (fun table : S → G => k (extendTable S 0 table))
  simp only [bind_map_left] at ht
  refine ht.symm.trans ?_
  apply _root_.EvalDistEq.bind_right
  intro ρ
  have he : extendTable S (0 : G) (Pi.map (fun _ : S => (· • g : F → G)) ρ) =
      fun i => extendTable S 0 ρ i • g := funext (extendTable_smul S ρ g)
  rw [he, hk ρ]

/-- A covered chronological execution has the uniform scalar-table law. -/
theorem weightedLabelOracle_scalar_table {F I M G α : Type} [Field F] [SampleableType F]
    [AddCommGroup G] [Module F G] [SampleableType G] [DecidableEq I]
    (terms : M → List (I × F)) (target : α → M) (g : G)
    (hg : Function.Bijective (· • g : F → G)) (κ : F)
    (oa : OracleComp (weightedInterfaceSpec I M G) α) (S : Finset I)
    (hS : WeightedInterfaceCovered S terms target oa) :
    (simulateQ (I →ₒ G).romImpl
      ((simulateQ (weightedLabelOracle terms id (fun r : G => κ • r)) oa).run [])).run' ∅ =ᵈ (do
      let ρ ← $ᵗ (S → F)
      weightedFixedRun (fun i => extendTable S 0 ρ i • g)
        (fun m => weightedValue (extendTable S 0 ρ) (terms m) • (κ • g)) oa) := by
  have h := simulateQ_romImpl_evalDistEq_finite_table S _
    (weightedLabelOracle_covered terms S target id (fun r : G => κ • r) oa hS) (0 : G)
  simp only [weightedLabelOracle_table] at h
  refine h.trans ?_
  refine scalar_table_transport g hg S
    (fun H => weightedFixedRun H (fun m => κ • weightedValue H (terms m)) oa)
    (fun ρ => weightedFixedRun (fun i => ρ i • g)
      (fun m => weightedValue ρ (terms m) • (κ • g)) oa) fun ρ => ?_
  simp only [weightedValue_smul_right, smul_smul, mul_comm]

/-- The scalar-table law holds jointly with the final verification target. -/
theorem weightedLabelTargetProgram_scalar_table {F I M G α : Type} [Field F] [SampleableType F]
    [AddCommGroup G] [Module F G] [SampleableType G] [DecidableEq I]
    (terms : M → List (I × F)) (target : α → M) (g : G)
    (hg : Function.Bijective (· • g : F → G)) (κ : F)
    (oa : OracleComp (weightedInterfaceSpec I M G) α) (S : Finset I)
    (hS : WeightedInterfaceCovered S terms target oa) :
    (simulateQ (I →ₒ G).romImpl
      (weightedLabelTargetProgram terms target id (fun r : G => κ • r) oa)).run' ∅ =ᵈ (do
      let ρ ← $ᵗ (S → F)
      let z ← weightedFixedRun (fun i => extendTable S 0 ρ i • g)
        (fun m => weightedValue (extendTable S 0 ρ) (terms m) • (κ • g)) oa
      return (z.1, z.2, weightedValue (extendTable S 0 ρ) (terms (target z.1)) • g)) := by
  have h := simulateQ_romImpl_evalDistEq_finite_table S _
    (weightedLabelTargetProgram_covered terms S target id (fun r : G => κ • r) oa hS) (0 : G)
  simp only [weightedLabelTargetProgram_table] at h
  refine h.trans ?_
  simp only [bind_pure_comp]
  refine scalar_table_transport g hg S
    (fun H => (fun z => (z.1, z.2, weightedValue H (terms (target z.1)))) <$>
      weightedFixedRun H (fun m => κ • weightedValue H (terms m)) oa)
    (fun ρ => (fun z => (z.1, z.2, weightedValue ρ (terms (target z.1)) • g)) <$>
      weightedFixedRun (fun i => ρ i • g)
        (fun m => weightedValue ρ (terms m) • (κ • g)) oa) fun ρ => ?_
  simp only [weightedValue_smul_right, smul_smul, mul_comm]

end GroupModel.LinearFunctional
