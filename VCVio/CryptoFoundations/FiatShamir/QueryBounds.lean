/-
Copyright (c) 2024 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma, Quang Dao
-/

module

public import VCVio.OracleComp.Coercions.Add.Basic
public import VCVio.OracleComp.QueryTracking.QueryBound

/-!
# Query-count bounds for Fiat-Shamir adversaries

This file defines the query budgets of adversaries against Fiat-Shamir signature schemes. A
chosen-message (CMA) adversary runs in
`OracleComp ((unifSpec + (M × Commit →ₒ Chal)) + (M →ₒ S'))`: it can sample uniformly, query
the random oracle that maps `(message, commitment)` to a challenge, and query the signing
oracle. A no-message (NMA) adversary has only the first two. Each budget bounds the number of
random-oracle or signing queries on every execution path, with `OracleComp.IsQueryBoundP`.
Uniform sampling is never counted. The file also defines `challengeSpaceInv`, the factor
`1 / |Chal|` in the quantitative security bounds.

## Main definitions

* `FiatShamir.hashQueryBound oa Q`: the CMA adversary `oa` makes at most `Q` random-oracle
  queries.
* `FiatShamir.signHashQueryBound oa qS qH`: the CMA adversary `oa` makes at most `qS` signing
  queries and at most `qH` random-oracle queries.
* `FiatShamir.nmaHashQueryBound oa Q`: the NMA adversary `oa` makes at most `Q` random-oracle
  queries.
* `FiatShamir.challengeSpaceInv Chal`: `(Fintype.card Chal)⁻¹` in `ℝ≥0∞`.

## Main statements

* `FiatShamir.nmaHashQueryBound_bind`: the budgets of `oa` and of each continuation add up.
* `FiatShamir.nmaHashQueryBound_liftComp_zero`: a lifted `ProbComp` makes no random-oracle
  queries.

## Implementation notes

The Fiat-Shamir transform for Σ-protocols and the Fiat-Shamir-with-aborts transform state their
security with the same budgets. The budgets live in the shared `FiatShamir` namespace, and the
with-aborts files refer to them by their full names.
-/

@[expose] public section

universe u v

open OracleComp OracleSpec

namespace FiatShamir

variable {Stmt Wit Commit PrvState Chal Resp : Type}
    {rel : Stmt → Wit → Bool}

section bounds

variable (M : Type)

/-- On every execution path, the Fiat-Shamir EUF-CMA adversary `oa` makes at most `Q`
random-oracle queries. Uniform-sampling and signing-oracle queries are not counted.

Defined as the generic predicate-targeted query bound `IsQueryBoundP` with the predicate
selecting the nested `.inl (.inr _)` (random-oracle) component of the index sum. -/
def hashQueryBound {S' α : Type}
    (oa : OracleComp ((unifSpec + (M × Commit →ₒ Chal)) + (M →ₒ S')) α) (Q : ℕ) : Prop :=
  OracleComp.IsQueryBoundP oa (· matches .inl (.inr _)) Q

/-- On every execution path, the Fiat-Shamir EUF-CMA adversary `oa` makes at most `qS`
signing-oracle queries and at most `qH` random-oracle queries. Uniform-sampling queries are not
counted.

Defined as the conjunction of two predicate-targeted query bounds `IsQueryBoundP`, one per
counted oracle. Since the two predicates select disjoint oracles, the conjunction is equivalent
to a single `IsQueryBound` with the budget pair `(qS, qH)`. -/
def signHashQueryBound {S' α : Type}
    (oa : OracleComp ((unifSpec + (M × Commit →ₒ Chal)) + (M →ₒ S')) α)
    (qS qH : ℕ) : Prop :=
  oa.IsQueryBoundP (· matches .inr _) qS ∧
  oa.IsQueryBoundP (· matches .inl (.inr _)) qH

/-- On every execution path, the NMA adversary `oa`, which has no signing oracle, makes at most
`Q` random-oracle queries. Uniform-sampling queries are not counted.

Defined as the generic predicate-targeted query bound `IsQueryBoundP` with the predicate
selecting the right (random-oracle) component of the index sum. -/
def nmaHashQueryBound {α : Type}
    (oa : OracleComp (unifSpec + (M × Commit →ₒ Chal)) α) (Q : ℕ) : Prop :=
  OracleComp.IsQueryBoundP oa (· matches .inr _) Q

@[simp]
lemma nmaHashQueryBound_query_bind_iff {α : Type}
    (t : (unifSpec + (M × Commit →ₒ Chal)).Domain)
    (oa : (unifSpec + (M × Commit →ₒ Chal)).Range t →
      OracleComp (unifSpec + (M × Commit →ₒ Chal)) α)
    (Q : ℕ) :
    nmaHashQueryBound (M := M) (Commit := Commit) (Chal := Chal)
      (oa := liftM ((unifSpec + (M × Commit →ₒ Chal)).query t) >>= oa) Q ↔
      (match t with
      | .inl _ => True
      | .inr _ => 0 < Q) ∧
      ∀ u,
        nmaHashQueryBound (M := M) (Commit := Commit) (Chal := Chal)
          (oa := oa u) (match t with
            | .inl _ => Q
            | .inr _ => Q - 1) := by
  simp only [nmaHashQueryBound, OracleComp.isQueryBoundP_query_bind_iff]
  cases t <;> simp

@[simp]
lemma nmaHashQueryBound_query_iff
    (t : (unifSpec + (M × Commit →ₒ Chal)).Domain) (Q : ℕ) :
    nmaHashQueryBound (M := M) (Commit := Commit) (Chal := Chal)
      (oa := liftM ((unifSpec + (M × Commit →ₒ Chal)).query t)) Q ↔
      match t with
      | .inl _ => True
      | .inr _ => 0 < Q := by
  simp only [nmaHashQueryBound, OracleComp.isQueryBoundP_query_iff]
  cases t <;> simp

lemma nmaHashQueryBound_mono {α : Type} {oa : OracleComp (unifSpec + (M × Commit →ₒ Chal)) α}
    {Q₁ Q₂ : ℕ}
    (h : nmaHashQueryBound (M := M) (Commit := Commit) (Chal := Chal) (oa := oa) Q₁)
    (hQ : Q₁ ≤ Q₂) :
    nmaHashQueryBound (M := M) (Commit := Commit) (Chal := Chal) (oa := oa) Q₂ :=
  OracleComp.IsQueryBoundP.mono h hQ

lemma nmaHashQueryBound_bind {α β : Type}
    {oa : OracleComp (unifSpec + (M × Commit →ₒ Chal)) α}
    {ob : α → OracleComp (unifSpec + (M × Commit →ₒ Chal)) β} {Q₁ Q₂ : ℕ}
    (h1 : nmaHashQueryBound (M := M) (Commit := Commit) (Chal := Chal) (oa := oa) Q₁)
    (h2 : ∀ x, nmaHashQueryBound (M := M) (Commit := Commit) (Chal := Chal) (oa := ob x) Q₂) :
    nmaHashQueryBound (M := M) (Commit := Commit) (Chal := Chal)
      (oa := oa >>= ob) (Q₁ + Q₂) :=
  OracleComp.isQueryBoundP_bind h1 (fun x _ => h2 x)

lemma nmaHashQueryBound_liftComp_zero {α : Type} (oa : ProbComp α) :
    nmaHashQueryBound (M := M) (Commit := Commit) (Chal := Chal)
      (oa := OracleComp.liftComp oa (unifSpec + (M × Commit →ₒ Chal))) 0 := by
  rw [nmaHashQueryBound, OracleComp.liftComp_def]
  refine OracleComp.IsQueryBoundP.simulateQ_of_step
    (p := fun _ : ℕ => False)
    (impl := ⟨fun t => (liftM (unifSpec.query t) :
      OracleComp (unifSpec + (M × Commit →ₒ Chal)) (unifSpec.Range t))⟩)
    (OracleComp.isQueryBoundP_false oa 0)
    (fun _ h => h.elim) ?_
  intro t _
  change (liftM ((unifSpec + (M × Commit →ₒ Chal)).query (Sum.inl t)) :
      OracleComp (unifSpec + (M × Commit →ₒ Chal)) _).IsQueryBoundP _ 0
  rw [OracleComp.isQueryBoundP_query_iff]
  simp

/-- The reciprocal `1 / |challenge|` of the size of a finite challenge space, in `ℝ≥0∞`. It is
the probability that a uniform challenge hits a fixed value, the factor that appears in the
quantitative Fiat-Shamir security bounds. -/
noncomputable def challengeSpaceInv (challenge : Type) [Fintype challenge] : ENNReal :=
  (Fintype.card challenge : ENNReal)⁻¹

end bounds

end FiatShamir
