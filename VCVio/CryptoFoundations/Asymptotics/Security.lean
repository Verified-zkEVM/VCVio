/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import VCVio.CryptoFoundations.SecExp.Measure
public import VCVio.OracleComp.QueryTracking.QueryBound
public import VCVio.CryptoFoundations.Asymptotics.Negligible

/-!
# Asymptotic Security Games

This file defines asymptotic security: a game is secure against a class of adversaries if
every adversary in the class has an advantage that is negligible in the security parameter. A
`SecurityGame` stores only the advantage function and is not tied to a specific experiment.
The same theorems (reductions, game hops, hybrid arguments) therefore apply to success, bias and
distinguishing advantages alike.

## Main definitions

- `SecurityGame Adv`: an advantage function `Adv → ℕ → ℝ≥0∞`, from an adversary and a security
  parameter to the adversary's advantage.
- `SecurityGame.secureAgainst g isPPT`: every adversary `A` with `isPPT A` has a negligible
  advantage `fun n => g.advantage A n`.

## Main statements

- `SecurityGame.secureAgainst_of_reduction`: a tight reduction transfers security.
- `SecurityGame.secureAgainst_of_poly_reduction`: a reduction with a polynomial loss factor
  transfers security.
- `SecurityGame.secureAgainst_of_close`: a game hop with a negligible additive loss preserves
  security.
- `SecurityGame.secureAgainst_of_close_reduction`: a reduction combined with such a game hop.
- `SecurityGame.secureAgainst_of_hybrid`: a hybrid argument over a fixed number of game hops.

## Implementation notes

The class of adversaries is an arbitrary predicate `isPPT : Adv → Prop`. The name suggests
probabilistic polynomial-time adversaries, but this file fixes no efficiency notion. A user
supplies one, for example a polynomial query bound such as `OracleComp.PolyQueries`.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal Filter

/-! ## Asymptotic Security Games

A security game is parameterized by an adversary type. The advantage function maps
each adversary and security parameter to a non-negative extended real.

The predicate `isPPT` is left abstract. A user specializes it to `OracleComp.PolyQueries` or
another efficiency notion. -/

/-- An asymptotic security game: maps each adversary and security parameter to an
advantage value. It stores the advantage rather than an experiment, so the same meta-theorems
work for success, bias and distinguishing advantages. -/
structure SecurityGame (Adv : Type*) where
  /-- The advantage of an adversary at a given security parameter. -/
  advantage : Adv → ℕ → ℝ≥0∞

namespace SecurityGame

variable {Adv : Type*}

/-- A game is **secure against the class of adversaries** `isPPT` if every adversary `A` with
`isPPT A` has negligible advantage: `fun n => g.advantage A n` is `negligible`. The predicate
`isPPT` is arbitrary and need not be an efficiency notion. -/
def secureAgainst (g : SecurityGame Adv) (isPPT : Adv → Prop) : Prop :=
  ∀ A, isPPT A → negligible (g.advantage A)

/-! ### Security reductions -/

/-- Basic security reduction: if there is a map `reduce : Adv → Adv'` that
preserves efficiency and the advantage of `g` is pointwise ≤ the advantage of `g'`
on the reduced adversary, then security of `g'` implies security of `g`. -/
theorem secureAgainst_of_reduction {Adv' : Type*}
    {g : SecurityGame Adv} {g' : SecurityGame Adv'}
    {isPPT : Adv → Prop} {isPPT' : Adv' → Prop}
    {reduce : Adv → Adv'}
    (hreduce : ∀ A, isPPT A → isPPT' (reduce A))
    (hbound : ∀ A n, g.advantage A n ≤ g'.advantage (reduce A) n)
    (hsecure : g'.secureAgainst isPPT') :
    g.secureAgainst isPPT := fun A hA =>
  negligible_of_le (hbound A) (hsecure (reduce A) (hreduce A hA))

/-! ### Game hopping -/

/-- **Game-hopping step**: if the advantage of `g₁` at every security parameter is at most the
advantage of `g₂` plus some negligible `ε`, and `g₂` is secure, then `g₁` is secure.

This is the fundamental lemma for game-hopping proofs: each "hop" from `g₁` to `g₂`
introduces at most `ε(n)` advantage loss, and `ε` is absorbed because negligible functions
are closed under addition. -/
theorem secureAgainst_of_close
    {g₁ g₂ : SecurityGame Adv} {isPPT : Adv → Prop}
    {ε : ℕ → ℝ≥0∞} (hε : negligible ε)
    (hclose : ∀ A, isPPT A → ∀ n, g₁.advantage A n ≤ g₂.advantage A n + ε n)
    (hsecure : g₂.secureAgainst isPPT) :
    g₁.secureAgainst isPPT := fun A hA =>
  negligible_of_le (hclose A hA) (negligible_add (hsecure A hA) hε)

/-- Game-hopping step with a reduction: if `reduce` maps the class `isPPT` into `isPPT'`, the
advantage of `g₁` with adversary `A` is at most the advantage of `g₂` with `reduce A` plus a
negligible `ε`, and `g₂` is secure against `isPPT'`, then `g₁` is secure against `isPPT`. -/
theorem secureAgainst_of_close_reduction {Adv' : Type*}
    {g₁ : SecurityGame Adv} {g₂ : SecurityGame Adv'}
    {isPPT : Adv → Prop} {isPPT' : Adv' → Prop}
    {reduce : Adv → Adv'}
    {ε : ℕ → ℝ≥0∞} (hε : negligible ε)
    (hreduce : ∀ A, isPPT A → isPPT' (reduce A))
    (hclose : ∀ A, isPPT A → ∀ n,
      g₁.advantage A n ≤ g₂.advantage (reduce A) n + ε n)
    (hsecure : g₂.secureAgainst isPPT') :
    g₁.secureAgainst isPPT := fun A hA =>
  negligible_of_le (hclose A hA)
    (negligible_add (hsecure (reduce A) (hreduce A hA)) hε)

/-! ### Polynomial-loss reductions -/

/-- **Polynomial-loss security reduction**: if there is a reduction `reduce : Adv → Adv'`
that preserves efficiency and the advantage of `g` is at most `loss(n)` times the
advantage of `g'` on the reduced adversary, then security of `g'` implies security of `g`.

This handles reductions where the adversary's advantage is amplified by a polynomial factor,
e.g., from a hybrid argument guessing which of `poly(n)` steps to exploit. -/
theorem secureAgainst_of_poly_reduction {Adv' : Type*}
    {g : SecurityGame Adv} {g' : SecurityGame Adv'}
    {isPPT : Adv → Prop} {isPPT' : Adv' → Prop}
    {reduce : Adv → Adv'}
    {loss : Polynomial ℕ}
    (hreduce : ∀ A, isPPT A → isPPT' (reduce A))
    (hbound : ∀ A n, g.advantage A n ≤ ↑(loss.eval n) * g'.advantage (reduce A) n)
    (hsecure : g'.secureAgainst isPPT') :
    g.secureAgainst isPPT := fun A hA =>
  negligible_of_le (hbound A)
    (negligible_polynomial_mul (hsecure (reduce A) (hreduce A hA)) loss)

/-- Combined game-hopping step with polynomial advantage loss and reduction. -/
theorem secureAgainst_of_close_poly_reduction {Adv' : Type*}
    {g₁ : SecurityGame Adv} {g₂ : SecurityGame Adv'}
    {isPPT : Adv → Prop} {isPPT' : Adv' → Prop}
    {reduce : Adv → Adv'}
    {loss : Polynomial ℕ}
    {ε : ℕ → ℝ≥0∞} (hε : negligible ε)
    (hreduce : ∀ A, isPPT A → isPPT' (reduce A))
    (hclose : ∀ A, isPPT A → ∀ n,
      g₁.advantage A n ≤ ↑(loss.eval n) * g₂.advantage (reduce A) n + ε n)
    (hsecure : g₂.secureAgainst isPPT') :
    g₁.secureAgainst isPPT := fun A hA =>
  negligible_of_le (hclose A hA)
    (negligible_add (negligible_polynomial_mul (hsecure (reduce A) (hreduce A hA)) loss) hε)

/-! ### Hybrid argument -/

/-- **Hybrid argument**: given `k + 1` games indexed by `0, 1, ..., k`, if the advantage in
each game `j < k` is at most the advantage in game `j + 1` plus a negligible `ε(n)`, and the
final game is secure, then the first game is also secure. The hypothesis is one-sided: it
bounds `games j` by `games (j + 1)`, not the difference in both directions.

The total advantage loss is at most `k · ε(n)`, which is negligible since `ε` is
negligible and `k` is constant. -/
theorem secureAgainst_of_hybrid
    {games : ℕ → SecurityGame Adv}
    {isPPT : Adv → Prop}
    {ε : ℕ → ℝ≥0∞} (hε : negligible ε)
    {k : ℕ}
    (hconsec : ∀ j < k, ∀ A, isPPT A → ∀ n,
      (games j).advantage A n ≤ (games (j + 1)).advantage A n + ε n)
    (hsecure : (games k).secureAgainst isPPT) :
    (games 0).secureAgainst isPPT := by
  induction k with
  | zero => exact hsecure
  | succ k ih =>
    exact ih (fun j _ => hconsec j (by omega))
      (secureAgainst_of_close hε (hconsec k (by omega)) hsecure)

end SecurityGame
