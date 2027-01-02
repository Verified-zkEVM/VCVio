/-
Copyright (c) 2026 Aleksei Voskresenskii. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksei Voskresenskii
-/

module

public import VCVio.OracleComp.QueryTracking.RandomOracle.ObservationApprox
public import VCVio.OracleComp.QueryTracking.RandomOracle.ObservationConditional

/-!
# Smoke tests for conditional bounded observations, lens transport, and approximate agreement

These elaboration checks verify that the public APIs of `ObservationConditional` and
`ObservationApprox` compose cleanly with `AgreeOnRestrictions`, `ReadsAtMost`,
`RandomOracleRouting.sharedLens`, and `measureETVDist` without additional typeclass noise.
-/

public section

open OracleSpec OracleComp
open scoped ENNReal

namespace ObservationConditionalApproxTest

example {D D' α : Type} {R : D → Type} {R' : D' → Type} [DecidableEq D] [DecidableEq D']
    (l : PFunctor.Lens (ofFn R).toPFunctor (ofFn R').toPFunctor)
    {q : ℕ} {p : OracleComp (unifSpec + ofFn R) α} (hp : ReadsAtMost q p) :
    ReadsAtMost q (p.mapLens (sumLens l)) :=
  hp.mapLens l

example {D D' α S R₀ : Type} [DecidableEq D] [DecidableEq D']
    (address : D → D') (field : D → S → R₀) {q : ℕ}
    {p : OracleComp (unifSpec + (D →ₒ R₀)) α} (hp : ReadsAtMost q p) :
    ReadsAtMost q (p.mapLens (RandomOracleRouting.sharedLens address field)) :=
  hp.mapLens_sharedLens address field

example {D α β : Type} {R : D → Type} [DecidableEq D] {q : ℕ}
    {μ ν : ProbComp ((d : D) → R d)} (h : AgreeOnRestrictions q μ ν)
    (p₁ : OracleComp (unifSpec + ofFn R) α) (p₂ : OracleComp (unifSpec + ofFn R) β)
    (z₁ : (α × QueryLog (ofFn R)) × (ofFn R).QueryCache)
    (hk : (freshKeysOfLog z₁.1.2).card ≤ q)
    (hp₂ : ReadsAtMostNew (q - (freshKeysOfLog z₁.1.2).card) z₁.2 p₂)
    (E : (β × QueryLog (ofFn R)) × (ofFn R).QueryCache → Prop) :
    Pr{let f ← μ; let x ← fixedTableLoggedRun p₁ f ∅;
        let y ← fixedTableLoggedRun p₂ f x.2}[x = z₁ ∧ E y] /
      Pr{let f ← μ; let x ← fixedTableLoggedRun p₁ f ∅}[x = z₁] =
    Pr{let f ← ν; let x ← fixedTableLoggedRun p₁ f ∅;
        let y ← fixedTableLoggedRun p₂ f x.2}[x = z₁ ∧ E y] /
      Pr{let f ← ν; let x ← fixedTableLoggedRun p₁ f ∅}[x = z₁] :=
  h.twoPhase_cond_eq p₁ p₂ z₁ hk hp₂ E

example {D : Type} {R : D → Type} {q : ℕ} {μ ν : ProbComp ((d : D) → R d)} :
    ApproxAgreeOnRestrictions q 0 μ ν ↔ AgreeOnRestrictions q μ ν :=
  approxAgreeOnRestrictions_zero_iff

example :
    ∃ (μ ν : ProbComp (Fin 3 → Bool)) (p : OracleComp (unifSpec + (Fin 3 →ₒ Bool)) Bool),
      ApproxAgreeOnRestrictions (R := fun _ : Fin 3 => Bool) 2 (1 / 4) μ ν ∧
      ReadsAtMost (R := fun _ : Fin 3 => Bool) 2 p ∧
      1 / 2 ≤ measureETVDist
        ((fun z => z.1.1) <$> (ν >>= fun f => fixedTableLoggedRun p f ∅))
        ((fun z => z.1.1) <$> (μ >>= fun f => fixedTableLoggedRun p f ∅)) :=
  exists_approxAgree_two_quarter_adaptive_half

end ObservationConditionalApproxTest
