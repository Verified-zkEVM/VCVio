/-
Copyright (c) 2026 zkSecurity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kobi Gurkan, Quang Dao, Devon Tuma
-/

module
public import VCVio.CryptoFoundations.GroupModel.LinearFunctional.SourceGroups
public import VCVio.CryptoFoundations.GroupModel.LinearFunctional.WeightedTrace

/-! # Algebraic adversaries against a hash-and-sign interface

A signature scheme over a pairing offers three kinds of query: uniform randomness, a hash on a
label of type `I`, and a signature on a message of type `M`. Hash and signature replies are
first-source points, received by an algebraic adversary as new group inputs. `sourceOracle`
forwards the queries to the scheme's oracles. Against a fixed table, `sourceReceived` lists what
the adversary has received, and its final explanation is valid over that list.
-/

public section

open OracleComp OracleSpec GroupModel.Interaction

namespace GroupModel.LinearFunctional

/-- Uniform randomness, a hash on a label, or a signature on a message. -/
abbrev SourceQuery (I M : Type) := (ℕ ⊕ I) ⊕ M

/-- Uniform samples are plain data; hash and signature points are group inputs. -/
@[expose] def SourceReply {I M : Type} : SourceQuery I M → Type
  | .inl (.inl n) => Fin (n + 1)
  | _ => Unit

/-- Forward each query to the scheme's oracles, delivering hash and signature points as new
first-source inputs. -/
@[expose, simps -isSimp] def sourceOracle {I M G₁ G₂ : Type} :
    QueryImpl (plainSpec (SourceGroup G₁ G₂) (SourceQuery I M) SourceReply)
      (OracleComp (weightedInterfaceSpec I M G₁)) where
  toFun
    | ⟨.inl (.inl n), _⟩ => do
        let r ← (weightedInterfaceSpec I M G₁).query (.inl (.inl n))
        return ⟨r, sourceInputs [] []⟩
    | ⟨.inl (.inr i), _⟩ => do
        let h ← (weightedInterfaceSpec I M G₁).query (.inl (.inr i))
        return ⟨(), sourceInputs [h] []⟩
    | ⟨.inr m, _⟩ => do
        let σ ← (weightedInterfaceSpec I M G₁).query (.inr m)
        return ⟨(), sourceInputs [σ] []⟩

/-- The inputs received after a chronological list of hash and signature replies, read from fixed
tables. -/
@[expose] def sourceReceived {I M G₁ G₂ : Type} (initial : Groups (SourceGroup G₁ G₂))
    (hash : I → G₁) (sign : M → G₁) (tr : List (I ⊕ M)) : Groups (SourceGroup G₁ G₂) :=
  sourceInputs (initial false ++ tr.map (Sum.elim hash sign)) (initial true)

/-- Answer the queries from fixed hash and signature tables. -/
@[expose, simps -isSimp] def sourceFixedOracle {I M G₁ G₂ : Type} (hash : I → G₁) (sign : M → G₁) :
    QueryImpl (plainSpec (SourceGroup G₁ G₂) (SourceQuery I M) SourceReply) ProbComp where
  toFun
    | ⟨.inl (.inl n), _⟩ => (fun r => ⟨r, sourceInputs [] []⟩) <$> (unifSpec.query n : ProbComp _)
    | ⟨.inl (.inr i), _⟩ => pure ⟨(), sourceInputs [hash i] []⟩
    | ⟨.inr m, _⟩ => pure ⟨(), sourceInputs [sign m] []⟩

/-- Before any reply, the received inputs are the initial ones. -/
@[simp] theorem sourceReceived_nil {I M G₁ G₂ : Type} (initial : Groups (SourceGroup G₁ G₂))
    (hash : I → G₁) (sign : M → G₁) : sourceReceived initial hash sign [] = initial := by
  funext s
  cases s <;> simp [sourceReceived, sourceInputs]

/-- A hash or signature reply extends the first-source inputs by its point. -/
private theorem sourceReceived_append_singleton {I M G₁ G₂ : Type}
    (initial : Groups (SourceGroup G₁ G₂)) (hash : I → G₁) (sign : M → G₁)
    (tr : List (I ⊕ M)) (q : I ⊕ M) :
    sourceReceived initial hash sign (tr ++ [q]) =
      extend (sourceReceived initial hash sign tr) (sourceInputs [q.elim hash sign] []) := by
  funext s
  cases s <;> simp [sourceReceived, sourceInputs, extend]

variable {F I M G₁ G₂ In Out : Type} [Zero F] [AddMonoid G₁] [AddMonoid G₂] [SMul F G₁]
  [SMul F G₂]

/-- A fixed-table run of the forwarded program is the adversary's own run against the fixed
oracle, with the received inputs read off the chronological replies. -/
theorem weightedFixedRun_sourceOracle
    (A : Adversary F (SourceGroup G₁ G₂) In (SourceQuery I M) SourceReply Out)
    (input : Message In (SourceGroup G₁ G₂)) (hash : I → G₁) (sign : M → G₁) :
    (fun z => (z.1, sourceReceived input.groups hash sign z.2)) <$>
      weightedFixedRun hash sign (simulateQ (forgetExplanations sourceOracle) (A.main input)) =
      A.run (sourceFixedOracle hash sign) input := by
  let impl₁ := (weightedFixedOracle hash sign) ∘ₛ (forgetExplanations sourceOracle
    : QueryImpl (explainedSpec F (SourceGroup G₁ G₂) (SourceQuery I M) SourceReply)
      (OracleComp (weightedInterfaceSpec I M G₁)))
  let impl₂ : QueryImpl (explainedSpec F (SourceGroup G₁ G₂) (SourceQuery I M) SourceReply)
      (StateT (Groups (SourceGroup G₁ G₂)) ProbComp) := ⟨fun q => StateT.mk fun basis => do
    let reply ← sourceFixedOracle hash sign q.value
    return (reply, extend basis reply.groups)⟩
  have hstep : ∀ q tr, Prod.map id (sourceReceived input.groups hash sign) <$>
      (impl₁ q).run tr = (impl₂ q).run (sourceReceived input.groups hash sign tr) := by
    intro ⟨⟨q, groups⟩, coeff⟩ tr
    rcases q with ((n | m) | m) <;>
      simp only [impl₁, impl₂, QueryImpl.apply_compose, forgetExplanations_apply,
        sourceOracle_apply, sourceFixedOracle_apply, simulateQ_map, simulateQ_spec_query,
        StateT.run_map, StateT.run_mk, bind_pure_comp, Functor.map_map]
    · change (Prod.map id (sourceReceived input.groups hash sign) <$>
        ((fun r => ((⟨r, sourceInputs [] []⟩ : Message _ (SourceGroup G₁ G₂)), tr)) <$>
          (unifSpec.query n : ProbComp _))) = _
      rw [Functor.map_map]
      change (fun r : Fin (n + 1) =>
          ((⟨r, sourceInputs [] []⟩ : Message _ (SourceGroup G₁ G₂)),
            sourceReceived input.groups hash sign tr)) <$> (unifSpec.query n : ProbComp _) =
        (fun r : Fin (n + 1) =>
          ((⟨r, sourceInputs [] []⟩ : Message _ (SourceGroup G₁ G₂)),
            extend (sourceReceived input.groups hash sign tr) (sourceInputs [] []))) <$>
          (unifSpec.query n : ProbComp _)
      congr 1
      refine funext fun r => Prod.ext rfl (funext fun s => ?_)
      cases s <;> simp [sourceReceived, sourceInputs, extend]
    all_goals
      simp only [weightedFixedOracle_apply, StateT.run, map_pure, Prod.map_apply', id_eq]
      exact congrArg pure (Prod.ext rfl (sourceReceived_append_singleton _ hash sign tr _))
  have h := map_run_simulateQ_eq_of_query_map_eq impl₁ impl₂
    (sourceReceived input.groups hash sign) hstep (A.main input) []
  rw [sourceReceived_nil] at h
  simpa only [impl₁, QueryImpl.simulateQ_compose, impl₂, Adversary.run,
    weightedFixedRun, Prod.map_def, id_eq] using h

/-- Every final explanation of a fixed-table run is valid over the inputs it received. -/
theorem weightedFixedRun_sourceOracle_valid
    (A : Adversary F (SourceGroup G₁ G₂) In (SourceQuery I M) SourceReply Out)
    (input : Message In (SourceGroup G₁ G₂)) (hash : I → G₁) (sign : M → G₁)
    (z : Explained F Out (SourceGroup G₁ G₂) × List (I ⊕ M))
    (hz : z ∈ support (weightedFixedRun hash sign
      (simulateQ (forgetExplanations sourceOracle) (A.main input)))) :
    z.1.Valid (sourceReceived input.groups hash sign z.2) := by
  apply A.run_valid (sourceFixedOracle hash sign) input
    (z.1, sourceReceived input.groups hash sign z.2)
  rw [← weightedFixedRun_sourceOracle, support_map]
  exact ⟨z, hz, rfl⟩

end GroupModel.LinearFunctional
