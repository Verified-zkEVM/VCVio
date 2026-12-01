/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Bridge.Encodings
public import HashSig.SLHDSA.SHAKE128s.Quantum.CanonicalOverlay
public import VCVio.OracleComp.QueryTracking.RandomOracle.FreshQuery
import ToMathlib.MeasureTheory.Measure.UniformTable.Adaptive
import all HashSig.SLHDSA.SHAKE128s.Quantum.CanonicalOverlay

/-!
# Sampling the full canonical SHAKE table

Each structural address depends on the secret seed and earlier structural responses. The
full table is obtained by exchanging the complete raw words in reverse rank order. Every
canonical response keeps its trailing bytes and every other address keeps its base answer.
-/

public section

open OracleComp OracleSpec

namespace SLHDSA.SHAKE128s.CanonicalOverlay

open CanonicalGraph ShareGame

local notation "extendHashTable" => OracleComp.extendTable (R := fun _ : Bytes => HashOutput)

/-- The possible canonical input addresses, over all public seeds and cell assignments. -/
noncomputable def canonicalDomain : Finset Bytes :=
  (Set.finite_range (fun p : Digest × Cells × StructuralNode =>
    canonicalInput p.1 p.2.1 p.2.2)).toFinset

/-- Every canonical input is in the finite canonical domain. -/
theorem canonicalInput_mem_canonicalDomain (publicSeed : Digest) (cells : Cells)
    (node : StructuralNode) : canonicalInput publicSeed cells node ∈ canonicalDomain := by
  classical
  rw [canonicalDomain, Set.Finite.mem_toFinset]
  exact ⟨(publicSeed, cells, node), rfl⟩

/-- Each structural address exposes its entire prescribed response in the full overlay. -/
theorem full_canonicalInput (setup : Setup) (base : Bytes → HashOutput)
    (node : StructuralNode) :
    full setup base (canonicalInput setup.publicSeed setup.table.1 node) =
      fullOutput setup.table.1 setup.table.2 node := by
  unfold full Setup.warm
  rw [Programming.cacheFrom_lookup, ite_eq_left (Programming.mem_order node)]
  rfl

/-- Evaluating the honest graph under the full table recovers its prescribed cells. -/
theorem value_full (setup : Setup) (base : Bytes → HashOutput) :
    value (⟨full setup base⟩ : HasQuery HashSpec Id) setup.secretSeed setup.publicSeed =
      setup.table.1 := by
  refine value_unique _ _ _ rfl (fun node => ?_)
  change Hashing.truncate (full setup base (canonicalInput setup.publicSeed setup.table.1 node)) =
    setup.table.1 (.structural node)
  rw [full_canonicalInput, truncate_fullOutput]

/-- Honest internal key generation at the full canonical table yields the setup's keys. -/
theorem keygenInternal_full (setup : Setup) (base : Bytes → HashOutput) :
    @Scheme.keygenInternal Id Id.instMonad
      (⟨full setup base⟩ : HasQuery HashSpec Id) setup.secretSeed setup.prf setup.publicSeed =
        (setup.sk, setup.pk) := by
  let handler : HasQuery HashSpec Id := ⟨full setup base⟩
  have hroot := @keygen_root_cell handler setup.secretSeed setup.prf setup.publicSeed
  rw [show value handler setup.secretSeed setup.publicSeed = setup.table.1 from value_full _ _]
    at hroot
  change @Merkle.node Id Id.instMonad handler setup.secretSeed setup.publicSeed
    (Hypertree.address (layers - 1) 0) subtreeHeight 0 = setup.pk.root at hroot
  change @Scheme.keygenInternal Id Id.instMonad handler _ _ _ = _
  simp only [Scheme.keygenInternal, bind, pure, hroot]
  rfl

/-- Restricting the full overlay to a domain containing its canonical addresses and extending
it by the same fixed answer recovers the full overlay at every byte string. -/
theorem extendTable_full (D : Finset Bytes) (setup : Setup) (base : D → HashOutput)
    (hD : ∀ node, canonicalInput setup.publicSeed setup.table.1 node ∈ D) :
    extendHashTable D (fun x : D => full setup (extendHashTable D base) x) =
      full setup (extendHashTable D base) := by
  classical
  funext input
  by_cases hx : input ∈ D
  · rw [extendTable, dite_eq_left hx]
  · have hnone : setup.warm input = none := by
      by_contra hne
      obtain ⟨node, heq⟩ := Programming.cacheFrom_empty_canonical _ _ _ _ _ hne
      exact hx (heq ▸ hD node)
    rw [extendTable, dite_eq_right hx, full, hnone]
    simp [extendTable, hx]

variable (D : Finset Bytes) (publicSeed : Digest)
variable (hD : ∀ cells parent, canonicalInput publicSeed cells parent ∈ D)

private def structuralAddress (secretSeed : Digest) (parent : StructuralNode)
    (outputs : Programming.Outputs) : D :=
  ⟨canonicalInput publicSeed (Programming.cellsOfOutputs secretSeed outputs) parent, hD _ _⟩

private theorem structuralAddress_update (secretSeed : Digest)
    (parent changed : StructuralNode) (h : parent.rank ≤ changed.rank)
    (outputs : Programming.Outputs) (answer : HashOutput) :
    structuralAddress D publicSeed hD secretSeed parent (Function.update outputs changed answer) =
      structuralAddress D publicSeed hD secretSeed parent outputs := by
  classical
  apply Subtype.ext
  apply canonicalInput_congr
  intro child hchild
  cases child with
  | secretSeed => rfl
  | structural child =>
      have hlt : child.rank < parent.rank := parent.child_rank_lt (.structural child) hchild
      have hne : child ≠ changed := fun he => by subst child; omega
      exact congrArg Hashing.truncate (Function.update_of_ne hne answer outputs)

private def rawWord (parent : StructuralNode) : HashOutput ≃
    (fun _ : StructuralNode => HashOutput) parent × (fun _ : StructuralNode => Unit) parent :=
  (Equiv.prodPUnit HashOutput).symm

private noncomputable def exchange (secretSeed : Digest) :
    ((D → HashOutput) × Programming.Outputs) ≃ ((D → HashOutput) × Programming.Outputs) :=
  Equiv.tableLabelExchangeList (structuralAddress D publicSeed hD secretSeed) rawWord
    (fun v => structuralAddress_update D publicSeed hD secretSeed v v le_rfl) Programming.order

private theorem exchange_symm_fst (secretSeed : Digest)
    (p : (D → HashOutput) × Programming.Outputs) :
    ((exchange D publicSeed hD secretSeed).symm p).1 =
      Equiv.tableLabelProgram (structuralAddress D publicSeed hD secretSeed) rawWord
        Programming.order p.1 p.2 := by
  apply Equiv.tableLabelExchangeList_symm_fst _ _ _ _ Programming.order_nodup
  exact Programming.order_pairwise.imp fun {v w} h =>
    structuralAddress_update D publicSeed hD secretSeed v w h

private theorem full_split_eq_exchange (secretSeed prf : Digest) (table : D → HashOutput)
    (outputs : Programming.Outputs) :
    (fun x : D => full ⟨prf, publicSeed, Programming.splitTable (secretSeed, outputs)⟩
      (extendHashTable D table) x) =
      ((exchange D publicSeed hD secretSeed).symm (table, outputs)).1 := by
  classical
  have houtput : fullOutput (Programming.splitTable (secretSeed, outputs)).1
      (Programming.splitTable (secretSeed, outputs)).2 = outputs :=
    funext fun _ => BitVec.extractLsb'_append_extractLsb'
  let input := structuralAddress D publicSeed hD secretSeed
  have hinj : Function.Injective (fun v => input v outputs) :=
    fun _ _ h => canonicalInput_parent (congrArg Subtype.val h)
  rw [exchange_symm_fst]
  funext x
  have hoverlay : ∀ parent, full
      ⟨prf, publicSeed, Programming.splitTable (secretSeed, outputs)⟩ (extendHashTable D table)
      (input parent outputs) = outputs parent := by
    intro parent
    let setup : Setup := ⟨prf, publicSeed, Programming.splitTable (secretSeed, outputs)⟩
    change full setup (extendHashTable D table)
      (canonicalInput setup.publicSeed setup.table.1 parent) = outputs parent
    rw [full_canonicalInput]
    exact congrFun houtput parent
  by_cases hx : ∃ v, input v outputs = x
  · obtain ⟨v, rfl⟩ := hx
    rw [hoverlay, Equiv.tableLabelProgram_apply_of_injective input rawWord _
      table outputs Programming.order_nodup hinj (Programming.mem_order v)]
    rfl
  · rw [Equiv.tableLabelProgram_apply_of_avoids input rawWord _ table outputs x
      (fun v _ he => hx ⟨v, he⟩)]
    unfold full ShareGame.Setup.warm
    rw [houtput]
    have hnone : Programming.cacheFrom publicSeed (Programming.cellsOfOutputs secretSeed outputs)
        outputs Programming.order ∅ x = none := by
      by_contra hn
      obtain ⟨v, hv⟩ := Programming.cacheFrom_empty_canonical _ _ _ _ _ hn
      exact hx ⟨v, Subtype.ext hv.symm⟩
    change (Programming.cacheFrom publicSeed (Programming.cellsOfOutputs secretSeed outputs)
      outputs Programming.order ∅ x).getD (extendHashTable D table x) = table x
    rw [hnone, Option.getD_none, OracleComp.extendTable_subtype]

include hD

/-- With fixed seeds, programming independent full graph responses over a uniform base table
produces a uniform full raw SHAKE table on the finite domain. -/
theorem uniformSample_full_split (secretSeed prf : Digest) :
    ((fun p : (D → HashOutput) × Programming.Outputs => fun input : D =>
      full ⟨prf, publicSeed, Programming.splitTable (secretSeed, p.2)⟩
        (extendHashTable D p.1) input) <$>
          ($ᵗ ((D → HashOutput) × Programming.Outputs) : ProbComp _)) =ᵈ
      ($ᵗ (D → HashOutput) : ProbComp _) := by
  classical
  have he := SampleableType.map_uniformSample_evalDistEq_of_bijective
    (exchange D publicSeed hD secretSeed).symm.bijective
  have hfull : (fun p : (D → HashOutput) × Programming.Outputs => fun input : D =>
      full ⟨prf, publicSeed, Programming.splitTable (secretSeed, p.2)⟩
        (extendHashTable D p.1) input) =
      Prod.fst ∘ (exchange D publicSeed hD secretSeed).symm :=
    funext fun p => full_split_eq_exchange D publicSeed hD secretSeed prf p.1 p.2
  rw [hfull]
  have hproject :
      Prod.fst <$> ((exchange D publicSeed hD secretSeed).symm <$>
        ($ᵗ ((D → HashOutput) × Programming.Outputs) : ProbComp _)) =ᵈ
        Prod.fst <$> ($ᵗ ((D → HashOutput) × Programming.Outputs) : ProbComp _) :=
    he.map Prod.fst
  rw [Functor.map_map] at hproject
  refine EvalDistEq.trans (m := ProbComp) (m' := ProbComp) (m'' := ProbComp) hproject ?_
  rw [SampleableType.uniformSample_prod_eq_bind]
  simp only [map_bind, map_pure]
  simpa only [bind_pure] using (EvalDistEq.bind_right ($ᵗ (D → HashOutput) : ProbComp _)
    (fun raw => EvalDistEq.bind_const ($ᵗ Programming.Outputs : ProbComp _) (pure raw)))

/-- The full overlaid raw table is uniform and independent of the secret seed. Together with
`value_full`, this permits observations of the complete table and the honest graph. -/
theorem uniformSample_full_with_seed (prf : Digest) :
    ((fun p : (D → HashOutput) × (Cells × Padding) =>
      ((fun input : D => full ⟨prf, publicSeed, p.2⟩ (extendHashTable D p.1) input),
        p.2.1 .secretSeed)) <$> ($ᵗ ((D → HashOutput) × (Cells × Padding)) : ProbComp _)) =ᵈ
      ($ᵗ ((D → HashOutput) × Digest) : ProbComp _) := by
  classical
  let observe := fun (base : D → HashOutput) (table : Cells × Padding) =>
    ((fun input : D => full ⟨prf, publicSeed, table⟩ (extendHashTable D base) input),
      table.1 .secretSeed)
  change (fun p : (D → HashOutput) × (Cells × Padding) => observe p.1 p.2) <$>
    ($ᵗ ((D → HashOutput) × (Cells × Padding)) : ProbComp _) =ᵈ _
  rw [SampleableType.uniformSample_prod_eq_bind (D → HashOutput) (Cells × Padding)]
  simp only [map_bind, map_pure]
  refine EvalDistEq.trans (m := ProbComp) (m' := ProbComp) (m'' := ProbComp)
    (EvalDistEq.bind_right ($ᵗ (D → HashOutput) : ProbComp _)
      (fun base => by
        simpa only [map_eq_bind_pure_comp, Function.comp_def] using
          (Programming.splitTable_uniform.map (observe base)).symm)) ?_
  simp only [SampleableType.uniformSample_prod_eq_bind Digest Programming.Outputs,
    bind_assoc, pure_bind]
  refine EvalDistEq.trans (m := ProbComp) (m' := ProbComp) (m'' := ProbComp)
    (OracleComp.EvalDistEq.bind_bind_swap ($ᵗ (D → HashOutput) : ProbComp _)
      ($ᵗ Digest : ProbComp _) _) ?_
  refine EvalDistEq.trans (m := ProbComp) (m' := ProbComp) (m'' := ProbComp)
    (EvalDistEq.bind_right ($ᵗ Digest : ProbComp _)
      (g := fun seed => do
        let table ← $ᵗ (D → HashOutput)
        pure (table, seed)) (fun secretSeed => ?_)) ?_
  · simpa only [SampleableType.uniformSample_prod_eq_bind (D → HashOutput) Programming.Outputs,
      map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def, observe,
      Programming.splitTable, Programming.cellsOfOutputs] using
        (uniformSample_full_split D publicSeed hD secretSeed prf).map
          (fun table => (table, secretSeed))
  · rw [SampleableType.uniformSample_prod_eq_bind (D → HashOutput) Digest]
    exact OracleComp.EvalDistEq.bind_bind_swap ($ᵗ Digest : ProbComp _)
      ($ᵗ (D → HashOutput) : ProbComp _) (fun seed table => pure (table, seed))

/-- The whole table and secret seed remain an independent uniform pair in the FIPS
205 answer encoding. The equivalence acts on each full response. -/
theorem uniformSample_full_wire_with_seed (prf : Digest) :
    ((fun p : (D → HashOutput) × (Cells × Padding) =>
      ((fun input : D => Bridge.answerEquiv
        (full ⟨prf, publicSeed, p.2⟩ (extendHashTable D p.1) input)), p.2.1 .secretSeed)) <$>
          ($ᵗ ((D → HashOutput) × (Cells × Padding)) : ProbComp _)) =ᵈ
      ($ᵗ ((D → FIPS205.Answer) × Digest) : ProbComp _) := by
  let e := (Equiv.piCongrRight (fun _ : D => Bridge.answerEquiv)).prodCongr (Equiv.refl Digest)
  have h := (uniformSample_full_with_seed D publicSeed hD prf).map e
  have hencoded : e <$> ($ᵗ ((D → HashOutput) × Digest) : ProbComp _) =ᵈ
      ($ᵗ ((D → FIPS205.Answer) × Digest) : ProbComp _) :=
    SampleableType.map_uniformSample_evalDistEq_of_bijective e.bijective
  rw [Functor.map_map] at h
  exact h.trans hencoded

end SLHDSA.SHAKE128s.CanonicalOverlay
