/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: VCVio Contributors
-/

module

public import VCVio.CryptoFoundations.VectorCommitment.Completeness
public import VCVio.CryptoFoundations.VectorCommitment.NonadaptiveCheck

/-!
# Identity and product vector commitments

This module defines the oracle-free identity commitment (`VectorCommitment.identityVC`) and the
concatenation product of two deterministic vector commitments (`DetVectorCommitment.append`),
together with their nonadaptive checks and perfect completeness proofs.

In the Fiat–Shamir compilation of interactive oracle reductions (ePrint 2025/2166, §11), plain
prover messages absorbed in the clear can be modeled as commitments under `identityVC` (with empty
proofs and zero oracle queries), and rounds mixing plain scalars and a Merkle tree correspond to
`identityVC.append merkleVC` (cf. Aria Naraghi's `Id × MT` bridging lemma O1 in
https://ethresear.ch/t/26382 and https://github.com/aryaethn/leanvm-pq-soundness).

## Main definitions

* `VectorCommitment.identityVC`: oracle-free deterministic vector commitment committing to `m` as
  `m` itself.
* `VectorCommitment.identityNonadaptiveCheck`: nonadaptive check with query budget `0`.
* `DetVectorCommitment.append`: product of two deterministic vector commitments over a shared
  message type, concatenating message vectors of lengths `ℓ₁` and `ℓ₂`.
* `DetVectorCommitment.appendNonadaptiveCheck`: combined nonadaptive check.
-/

public section

open OracleComp OracleSpec

universe uX uM

namespace VectorCommitment

section Identity

variable (X : Type uX) (Y Msg : Type) (ℓ : ℕ) [DecidableEq Msg]

/-- Oracle-free identity vector commitment: `Commit(m) = (m, ())`, empty opening `()`, and
`Check(cm, Q, ans, ())` checks `PartialVec.Agrees (fun i ↦ some (cm i)) ans` with no oracle
calls. -/
@[expose]
def identityVC : DetVectorCommitment X Y Msg (Fin ℓ → Msg) Unit Unit ℓ where
  commit m := pure (m, ())
  opening _ _ := ()
  check cm ans _ := pure (decide (PartialVec.Agrees (fun i ↦ some (cm i)) ans))

variable {X Y Msg ℓ}

/-- Nonadaptive check for `identityVC`, emitting an empty log when `cm` agrees with `ans` and
failing before any oracle query otherwise. Its query complexity is identically `0`. -/
@[expose]
def identityNonadaptiveCheck [DecidableEq Y] :
    (identityVC X Y Msg ℓ).toVectorCommitment.NonadaptiveCheck where
  log cm ans _ := if PartialVec.Agrees (fun i ↦ some (cm i)) ans then some [] else none
  check_eq cm ans _ := by
    by_cases h : PartialVec.Agrees (fun i ↦ some (cm i)) ans <;>
      simp [identityVC, DetVectorCommitment.toVectorCommitment, h, QueryLog.recheck]
  qVC _ := 0
  qVC_mono _ _ _ := le_rfl
  length_le cm ans pf L h := by
    by_cases ha : PartialVec.Agrees (fun i ↦ some (cm i)) ans
    · simp only [ha, ↓reduceIte, Option.some.injEq] at h
      subst h
      simp
    · simp [ha] at h

/-- `identityVC` satisfies perfect completeness against every fixed oracle function. -/
theorem identityVC_perfectlyComplete :
    (identityVC X Y Msg ℓ).PerfectlyComplete := by
  intro H m Q z hz
  simp only [identityVC, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  change decide (PartialVec.Agrees (fun i ↦ some (m i)) (PartialVec.restrict m Q)) = true
  rw [decide_eq_true_eq]
  intro q a ha
  simp only [PartialVec.restrict_apply] at ha
  split_ifs at ha
  exact ha

end Identity

end VectorCommitment

namespace DetVectorCommitment

section Append

variable {X : Type uX} {Y : Type} {Msg : Type uM} {Cm₁ Td₁ Pf₁ Cm₂ Td₂ Pf₂ : Type}
  {ℓ₁ ℓ₂ : ℕ}

/-- Project the left prefix `Fin ℓ₁` out of a length-`(ℓ₁ + ℓ₂)` vector. -/
@[expose]
def splitLeft {α : Type*} (v : Fin (ℓ₁ + ℓ₂) → α) : Fin ℓ₁ → α :=
  fun i ↦ v (Fin.castAdd ℓ₂ i)

/-- Project the right suffix `Fin ℓ₂` out of a length-`(ℓ₁ + ℓ₂)` vector. -/
@[expose]
def splitRight {α : Type*} (v : Fin (ℓ₁ + ℓ₂) → α) : Fin ℓ₂ → α :=
  fun i ↦ v (Fin.natAdd ℓ₁ i)

/-- Restrict an index set `Q ⊆ Fin (ℓ₁ + ℓ₂)` to the left factor `Fin ℓ₁`. -/
@[expose]
def splitSetLeft (Q : Finset (Fin (ℓ₁ + ℓ₂))) : Finset (Fin ℓ₁) :=
  Finset.univ.filter fun i ↦ Fin.castAdd ℓ₂ i ∈ Q

/-- Restrict an index set `Q ⊆ Fin (ℓ₁ + ℓ₂)` to the right factor `Fin ℓ₂`. -/
@[expose]
def splitSetRight (Q : Finset (Fin (ℓ₁ + ℓ₂))) : Finset (Fin ℓ₂) :=
  Finset.univ.filter fun i ↦ Fin.natAdd ℓ₁ i ∈ Q

@[simp]
theorem splitLeft_restrict (m : Fin (ℓ₁ + ℓ₂) → Msg) (Q : Finset (Fin (ℓ₁ + ℓ₂))) :
    splitLeft (PartialVec.restrict m Q) =
      PartialVec.restrict (splitLeft m) (splitSetLeft Q) := by
  funext i
  simp [splitLeft, splitSetLeft]

@[simp]
theorem splitRight_restrict (m : Fin (ℓ₁ + ℓ₂) → Msg) (Q : Finset (Fin (ℓ₁ + ℓ₂))) :
    splitRight (PartialVec.restrict m Q) =
      PartialVec.restrict (splitRight m) (splitSetRight Q) := by
  funext i
  simp [splitRight, splitSetRight]

theorem card_dom_splitLeft_le (ans : PartialVec (ℓ₁ + ℓ₂) Msg) :
    (PartialVec.dom (splitLeft ans)).card ≤ ans.dom.card := by
  refine Finset.card_le_card_of_injOn (Fin.castAdd ℓ₂) (fun i hi ↦ ?_)
    (fun _ _ _ _ h ↦ Fin.castAdd_injective _ _ h)
  simpa [PartialVec.mem_dom, splitLeft] using hi

theorem card_dom_splitRight_le (ans : PartialVec (ℓ₁ + ℓ₂) Msg) :
    (PartialVec.dom (splitRight ans)).card ≤ ans.dom.card := by
  refine Finset.card_le_card_of_injOn (Fin.natAdd ℓ₁) (fun i hi ↦ ?_)
    (fun _ _ _ _ h ↦ Fin.natAdd_injective _ _ h)
  simpa [PartialVec.mem_dom, splitRight] using hi

/-- Concatenate two deterministic vector commitments over the same oracle and message type. -/
@[expose]
def append (vc₁ : DetVectorCommitment X Y Msg Cm₁ Td₁ Pf₁ ℓ₁)
    (vc₂ : DetVectorCommitment X Y Msg Cm₂ Td₂ Pf₂ ℓ₂) :
    DetVectorCommitment X Y Msg (Cm₁ × Cm₂) (Td₁ × Td₂) (Pf₁ × Pf₂) (ℓ₁ + ℓ₂) where
  commit m := do
    let z₁ ← vc₁.commit (splitLeft m)
    let z₂ ← vc₂.commit (splitRight m)
    pure ((z₁.1, z₂.1), (z₁.2, z₂.2))
  opening Q td := (vc₁.opening (splitSetLeft Q) td.1, vc₂.opening (splitSetRight Q) td.2)
  check cm ans pf := do
    let b₁ ← vc₁.check cm.1 (splitLeft ans) pf.1
    let b₂ ← vc₂.check cm.2 (splitRight ans) pf.2
    pure (b₁ && b₂)

/-- Combine two nonadaptive-check deterministic vector commitments so proof parsing runs upfront
(`OutputIO`) before `QueryLog.recheck (l₁ ++ l₂)` (`CheckIO`, ePrint 2025/2166, Def 8.1). -/
@[expose]
def appendNonadaptive [DecidableEq Y]
    {vc₁ : DetVectorCommitment X Y Msg Cm₁ Td₁ Pf₁ ℓ₁}
    {vc₂ : DetVectorCommitment X Y Msg Cm₂ Td₂ Pf₂ ℓ₂}
    (chk₁ : vc₁.toVectorCommitment.NonadaptiveCheck)
    (chk₂ : vc₂.toVectorCommitment.NonadaptiveCheck) :
    DetVectorCommitment X Y Msg (Cm₁ × Cm₂) (Td₁ × Td₂) (Pf₁ × Pf₂) (ℓ₁ + ℓ₂) where
  commit := (vc₁.append vc₂).commit
  opening := (vc₁.append vc₂).opening
  check cm ans pf :=
    ((do let l₁ ← chk₁.log cm.1 (splitLeft ans) pf.1
         let l₂ ← chk₂.log cm.2 (splitRight ans) pf.2
         pure (l₁ ++ l₂)).elim (pure false) QueryLog.recheck)

/-- Nonadaptive check witness for `DetVectorCommitment.appendNonadaptive`. -/
@[expose]
def appendNonadaptiveCheck [DecidableEq Y]
    {vc₁ : DetVectorCommitment X Y Msg Cm₁ Td₁ Pf₁ ℓ₁}
    {vc₂ : DetVectorCommitment X Y Msg Cm₂ Td₂ Pf₂ ℓ₂}
    (chk₁ : vc₁.toVectorCommitment.NonadaptiveCheck)
    (chk₂ : vc₂.toVectorCommitment.NonadaptiveCheck) :
    (appendNonadaptive chk₁ chk₂).toVectorCommitment.NonadaptiveCheck where
  log cm ans pf := do
    let l₁ ← chk₁.log cm.1 (splitLeft ans) pf.1
    let l₂ ← chk₂.log cm.2 (splitRight ans) pf.2
    pure (l₁ ++ l₂)
  check_eq _ _ _ := rfl
  qVC q := chk₁.qVC q + chk₂.qVC q
  qVC_mono _ _ h := Nat.add_le_add (chk₁.qVC_mono h) (chk₂.qVC_mono h)
  length_le cm ans pf L h := by
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨l₁, hl₁, l₂, hl₂, rfl⟩ := h
    rw [List.length_append]
    exact Nat.add_le_add
      (chk₁.length_le_of_card_le hl₁ (card_dom_splitLeft_le ans))
      (chk₂.length_le_of_card_le hl₂ (card_dom_splitRight_le ans))

/-- Concatenating two perfectly complete deterministic vector commitments preserves perfect
completeness. -/
theorem append_perfectlyComplete
    {vc₁ : DetVectorCommitment X Y Msg Cm₁ Td₁ Pf₁ ℓ₁}
    {vc₂ : DetVectorCommitment X Y Msg Cm₂ Td₂ Pf₂ ℓ₂}
    (h₁ : vc₁.PerfectlyComplete) (h₂ : vc₂.PerfectlyComplete) :
    (vc₁.append vc₂).PerfectlyComplete := by
  intro H m Q z hz
  simp only [append, simulateQ_bind, simulateQ_pure, mem_support_bind_iff,
    support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := hz
  have hc₁ := h₁ H (splitLeft m) (splitSetLeft Q) z₁ hz₁
  have hc₂ := h₂ H (splitRight m) (splitSetRight Q) z₂ hz₂
  simp only [append, splitLeft_restrict, splitRight_restrict, evalWithAnswerFn_bind,
    evalWithAnswerFn_pure, hc₁, hc₂, Bool.and_self]

/-- Nonadaptive concatenation preserves perfect completeness whenever both component schemes are
perfectly complete and checked via `chk₁`, `chk₂`. -/
theorem appendNonadaptive_perfectlyComplete [DecidableEq Y]
    {vc₁ : DetVectorCommitment X Y Msg Cm₁ Td₁ Pf₁ ℓ₁}
    {vc₂ : DetVectorCommitment X Y Msg Cm₂ Td₂ Pf₂ ℓ₂}
    {chk₁ : vc₁.toVectorCommitment.NonadaptiveCheck}
    {chk₂ : vc₂.toVectorCommitment.NonadaptiveCheck}
    (h₁ : vc₁.PerfectlyComplete) (h₂ : vc₂.PerfectlyComplete) :
    (appendNonadaptive chk₁ chk₂).PerfectlyComplete := by
  intro H m Q z hz
  simp only [appendNonadaptive, append, simulateQ_bind, simulateQ_pure, mem_support_bind_iff,
    support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := hz
  have hc₁ := h₁ H (splitLeft m) (splitSetLeft Q) z₁ hz₁
  have hc₂ := h₂ H (splitRight m) (splitSetRight Q) z₂ hz₂
  have hs₁ : chk₁.checkOn (fun x ↦ some (H x)) z₁.1
      (PartialVec.restrict (splitLeft m) (splitSetLeft Q))
      (vc₁.opening (splitSetLeft Q) z₁.2) = true := by
    have hsim : simulateQ (VectorCommitment.fixedOracleImpl H)
        (vc₁.toVectorCommitment.check z₁.1 (PartialVec.restrict (splitLeft m) (splitSetLeft Q))
          (vc₁.opening (splitSetLeft Q) z₁.2)) = pure true := by
      rw [DetVectorCommitment.toVectorCommitment,
        VectorCommitment.simulateQ_fixedOracleImpl_liftComp, hc₁]
    rw [chk₁.simulateQ_check H] at hsim
    exact eq_of_mem_support_pure (by rw [← hsim, support_pure]; rfl)
  have hs₂ : chk₂.checkOn (fun x ↦ some (H x)) z₂.1
      (PartialVec.restrict (splitRight m) (splitSetRight Q))
      (vc₂.opening (splitSetRight Q) z₂.2) = true := by
    have hsim : simulateQ (VectorCommitment.fixedOracleImpl H)
        (vc₂.toVectorCommitment.check z₂.1 (PartialVec.restrict (splitRight m) (splitSetRight Q))
          (vc₂.opening (splitSetRight Q) z₂.2)) = pure true := by
      rw [DetVectorCommitment.toVectorCommitment,
        VectorCommitment.simulateQ_fixedOracleImpl_liftComp, hc₂]
    rw [chk₂.simulateQ_check H] at hsim
    exact eq_of_mem_support_pure (by rw [← hsim, support_pure]; rfl)
  cases hl₁ : chk₁.log z₁.1 (PartialVec.restrict (splitLeft m) (splitSetLeft Q))
      (vc₁.opening (splitSetLeft Q) z₁.2) with
  | none =>
    rw [VectorCommitment.NonadaptiveCheck.checkOn, hl₁] at hs₁
    simp at hs₁
  | some l₁ =>
    cases hl₂ : chk₂.log z₂.1 (PartialVec.restrict (splitRight m) (splitSetRight Q))
        (vc₂.opening (splitSetRight Q) z₂.2) with
    | none =>
      rw [VectorCommitment.NonadaptiveCheck.checkOn, hl₂] at hs₂
      simp at hs₂
    | some l₂ =>
      simp only [appendNonadaptive, append, splitLeft_restrict, splitRight_restrict, hl₁, hl₂,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.elim_some,
        QueryLog.evalWithAnswerFn_recheck, List.all_append]
      rw [VectorCommitment.NonadaptiveCheck.checkOn, hl₁, Option.elim_some,
        QueryLog.agreesWith_ofFn_some, QueryLog.evalWithAnswerFn_recheck] at hs₁
      rw [VectorCommitment.NonadaptiveCheck.checkOn, hl₂, Option.elim_some,
        QueryLog.agreesWith_ofFn_some, QueryLog.evalWithAnswerFn_recheck] at hs₂
      simp [hs₁, hs₂]

end Append

end DetVectorCommitment
