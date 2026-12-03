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

/-! # Chronological execution of weighted signature queries

Hash labels and messages have independent types. A signing request combines a finite list of
bases through the same private oracle used for direct hash requests. Only the returned group
point extends the chronological transcript. The shared extractor records representations as
replies arrive. Their fixed-table law preserves these occurrences without enumerating either type.
-/

public section

open OracleComp OracleSpec GroupModel.LinearFunctional

namespace GroupModel.LinearFunctional

/-- Interpret a weighted list using a fixed table. -/
@[expose] def weightedValue {F I R : Type} [AddMonoid R] [SMul F R]
    (table : I → R) (ts : List (I × F)) : R := (ts.map fun t => t.2 • table t.1).sum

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
@[expose] def weightedLabelTargetProgram {F I M R G α : Type} [AddMonoid R] [SMul F R]
    (terms : M → List (I × F)) (target : α → M) (hash sign : R → G)
    (oa : OracleComp (weightedInterfaceSpec I M G) α) :
    OracleComp (unifSpec + (I →ₒ R)) (α × List (I ⊕ M) × R) := do
  let (out, tr) ← (simulateQ (weightedLabelOracle terms hash sign) oa).run []
  let r ← liftM (weightedQuery (terms (target out)))
  return (out, tr, r)

/-- Fixed-table interpretation also retains the final verification value. -/
theorem weightedLabelTargetProgram_table {F I M R G α : Type} [AddMonoid R] [SMul F R]
    (terms : M → List (I × F)) (table : I → R) (target : α → M) (hash sign : R → G)
    (oa : OracleComp (weightedInterfaceSpec I M G) α) :
    simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table))
      (weightedLabelTargetProgram terms target hash sign oa) =
      (fun z => (z.1, z.2, weightedValue table (terms (target z.1)))) <$>
        weightedFixedRun (hash ∘ table) (fun m => sign (weightedValue table (terms m))) oa := by
  simp [weightedLabelTargetProgram, weightedLabelOracle_table, simulateQ_unifFwd_weightedQuery,
    weightedValue, weightedFixedRun]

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

end GroupModel.LinearFunctional
