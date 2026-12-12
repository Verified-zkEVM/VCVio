/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.ProgramLogic.Tactics
public import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
public import Mathlib.Algebra.Field.ZMod

/-!
# North star, tier 8: independence and conditioning

Steps that a paper takes from independence, conditioning and framing rather than from the order of
binds. They cover the law of a value derived from independent draws, an event on independent
parts, pairwise independence of an affine hash, a draw conditioned on an event, and the answer of
a random oracle at a fresh point. Separation logics for probabilistic programs state these steps
as rules. Each gap names the missing step and, where there is one, the rule of Bluebell's logic
(arXiv 2402.18708) that states it, under its name in `Foxglove/Rules.lean` of
NethermindEth/Foxglove at `e419531`.

| | `pvcgen` alone | with a hint | gap |
|---|---|---|---|
| Independence and conditioning | 2 | 0 | 11 |

Conditional independence given a fair coin closes, and so does framing a draw that the rest of the
program ignores. The gaps have four causes.

* **Joint laws and products.** `pvcgen` does not split a uniform draw on a product into draws on
  its coordinates (`SampleableType.uniformSample_prod_eq_bind`; `PROD_SPLIT`). It evaluates the
  inner probability of an event on a masked value to a constant but does not take the constant out
  of the expectation over the outer value (`wp_const_mul`; `PROD_UNSPLIT`). It reindexes a sum
  along a bijection only when the summand applies that bijection to the index. So it misses the
  bijection of a pair of draws in the joint law of a one-time pad, and the swap that makes a
  rejection sampler symmetric (`C_TRANSF`).
* **Counting.** The probability that an affine hash meets two conditions is the number of solutions
  of a linear system over `p ^ 2`, and `pvcgen` leaves the double sum. No rule states this: it is
  algebra.
* **Closing arithmetic.** A sum of a point indicator behind a division,
  `∑ x, (if x = c then u else 0) / k`, is not collapsed, and over an answer type without
  `DecidableEq` the collapse needs `classical`. In `ℝ≥0∞` the cancellation `k * k⁻¹ = 1` needs
  `k ≠ 0`, which `pvcgen` does not derive from `Fact p.Prime` or from membership in a `Finset`.
* **Random-oracle state.** A query is fresh when the cache that the earlier run leaves has no
  entry for it, on the support of that run. `pvcgen` cannot use such a support invariant under the
  expectation (`wp_congr_of_support`; `WP_ST_FRAME`). It resolves a lookup at a second point only
  from a hypothesis in the orientation of `QueryCache.cacheQuery_of_ne`, and it stops before the
  answer draws of two queries, which a second call evaluates.
-/

public section

open OracleSpec OracleComp OracleComp.ProgramLogic ENNReal
open scoped OracleComp.ProgramLogic

namespace VCVioTest.ProgramLogic.NorthStar.Independence

/-! ## Joint laws of derived values -/

/- gap(pvcgen, 2026-12-08): XOR with an independent uniform key is a bijection of the pair, so
`(k₁ ^^^ k₂, k₂)` is uniform. Missing: reindexing the double sum that `pvcgen` leaves by that
bijection (`SampleableType.map_uniformSample_evalDistEq_of_bijective`); the reindexing in
`pvcgen`'s finish works on one sum at a time, and the inner index also occurs alone.
Rule: `C_TRANSF`. -/
example (n : ℕ) :
    (do let k₁ ← $ᵗ BitVec n; let k₂ ← $ᵗ BitVec n; pure (k₁ ^^^ k₂, k₂) : ProbComp _) =ᵈ
      (do let a ← $ᵗ BitVec n; let b ← $ᵗ BitVec n; pure (a, b) : ProbComp _) := by
  fail_if_success (pvcgen; done)
  have h := SampleableType.map_uniformSample_evalDistEq_of_bijective
    (Function.Involutive.bijective (f := fun z : BitVec n × BitVec n => (z.1 ^^^ z.2, z.2))
      fun z => by simp [BitVec.xor_assoc])
  simpa only [SampleableType.uniformSample_prod_eq_bind, map_bind, map_pure] using h

/- gap(pvcgen, 2026-12-08): a message and its one-time-pad encryption under a fresh key are
independent, so an event on both has the product probability. Missing: `pvcgen` evaluates the
probability over the key to a constant but does not take it out of the expectation over the
message (`wp_const_mul`). Rule: `PROD_UNSPLIT`. -/
example (n : ℕ) (mx : ProbComp (BitVec n)) (p q : BitVec n → Prop) :
    Pr{let m ← mx; let k ← $ᵗ BitVec n}[p m ∧ q (m ^^^ k)] =
      Pr{let m ← mx}[p m] * Pr{let c ← $ᵗ BitVec n}[q c] := by
  fail_if_success (pvcgen; done)
  pvcgen
  rw [prEvent_eq_wp_propInd, ← wp_const_mul]
  congr 1
  funext m
  split_ifs with h <;> simp [h]

/- gap(pvcgen, 2026-12-08): the coordinates of a uniform pair are independent. Missing: splitting
the draw on the product into draws on its coordinates (`SampleableType.uniformSample_prod_eq_bind`),
after which `pvcgen` closes the goal. Rule: `PROD_SPLIT`. -/
example {α β : Type} [SampleableType α] [SampleableType β] (p : α → Prop) (q : β → Prop) :
    Pr{let z ← $ᵗ (α × β)}[p z.1 ∧ q z.2] =
      Pr{let a ← $ᵗ α}[p a] * Pr{let b ← $ᵗ β}[q b] := by
  fail_if_success (pvcgen; done)
  rw [SampleableType.uniformSample_prod_eq_bind]
  pvcgen

/- gap(pvcgen, 2026-12-08): the same for a mask drawn uniformly from an additive group. Missing: as
for the one-time pad (`wp_const_mul`). Rule: `PROD_UNSPLIT`. -/
example {G : Type} [AddCommGroup G] [SampleableType G] (mx : ProbComp G) (p q : G → Prop) :
    Pr{let m ← mx; let r ← $ᵗ G}[p m ∧ q (m + r)] =
      Pr{let m ← mx}[p m] * Pr{let c ← $ᵗ G}[q c] := by
  fail_if_success (pvcgen; done)
  pvcgen
  rw [prEvent_eq_wp_propInd, ← wp_const_mul]
  congr 1
  funext m
  split_ifs with h <;> simp [h]

/-! ## Pairwise independence -/

/- gap(pvcgen, 2026-12-08): the affine hash `a * x + b` with uniform `a` and `b` is pairwise
independent. Missing: counting the solutions of the linear system, one since `x₁ ≠ x₂`; `pvcgen`
leaves the double sum of the indicator. No rule: this is algebra. -/
/-- Two distinct inputs of the affine hash `a * x + b` over `ZMod p`, with `a` and `b` uniform, hit
any two outputs with probability `1 / p ^ 2`. -/
theorem prEvent_affine_pair {p : ℕ} [Fact p.Prime] (x₁ x₂ y₁ y₂ : ZMod p) (hx : x₁ ≠ x₂) :
    Pr{let a ← $ᵗ ZMod p; let b ← $ᵗ ZMod p}[a * x₁ + b = y₁ ∧ a * x₂ + b = y₂] =
      ((p : ℝ≥0∞) ^ 2)⁻¹ := by
  fail_if_success (pvcgen; done)
  have hd : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, a₀ * (x₁ - x₂) = y₁ - y₂ := ⟨_, div_mul_cancel₀ _ hd⟩
  have hprod : Pr{let a ← $ᵗ ZMod p; let b ← $ᵗ ZMod p}[a * x₁ + b = y₁ ∧ a * x₂ + b = y₂] =
      Pr{let z ← $ᵗ (ZMod p × ZMod p)}[z.1 * x₁ + z.2 = y₁ ∧ z.1 * x₂ + z.2 = y₂] := by
    rw [SampleableType.uniformSample_prod_eq_bind]
    simp
  have hfilter : (Finset.univ.filter fun z : ZMod p × ZMod p =>
      z.1 * x₁ + z.2 = y₁ ∧ z.1 * x₂ + z.2 = y₂) = {(a₀, y₂ - a₀ * x₂)} := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨h₁, h₂⟩
      have ha : a = a₀ := mul_right_cancel₀ hd (by linear_combination h₁ - h₂ - ha₀)
      exact ⟨ha, by rw [← ha]; linear_combination h₂⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨by linear_combination ha₀, by ring⟩
  rw [hprod, SampleableType.prEvent_uniformSample, hfilter]
  simp [ZMod.card, sq]

/- gap(pvcgen, 2026-12-08): two distinct inputs collide only when `a = 0`, which `pvcgen` finds.
Missing: collapsing the sum of the point indicator behind the division (`ite_div`,
`Finset.sum_ite_eq'`) and `p / p = 1`. No rule: this is arithmetic. -/
example {p : ℕ} [Fact p.Prime] (x₁ x₂ : ZMod p) (hx : x₁ ≠ x₂) :
    Pr{let a ← $ᵗ ZMod p; let b ← $ᵗ ZMod p}[a * x₁ + b = a * x₂ + b] = (p : ℝ≥0∞)⁻¹ := by
  fail_if_success (pvcgen; done)
  pvcgen
  have hp0 : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [ite_div, ENNReal.zero_div, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    ENNReal.div_self hp0 (ENNReal.natCast_ne_top p), one_div]

/- gap(pvcgen, 2026-12-08): given the tag of one message, a tag guessed for another is correct with
probability `1 / p`, the step of the one-time MAC. Missing: the counting of the first example for
the joint probability; `pvcgen` evaluates the marginal on the right, but `p * p⁻¹ = 1` needs
`p ≠ 0`. No rule: this is algebra. -/
example {p : ℕ} [Fact p.Prime] (m m' t t' : ZMod p) (hm : m ≠ m') :
    Pr{let a ← $ᵗ ZMod p; let b ← $ᵗ ZMod p}[a * m' + b = t' ∧ a * m + b = t] =
      Pr{let a ← $ᵗ ZMod p; let b ← $ᵗ ZMod p}[a * m + b = t] * (p : ℝ≥0∞)⁻¹ := by
  fail_if_success (pvcgen; done)
  have hmarg : Pr{let a ← $ᵗ ZMod p; let b ← $ᵗ ZMod p}[a * m + b = t] = (p : ℝ≥0∞)⁻¹ := by
    pvcgen
    have hp0 : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    rw [ENNReal.mul_inv_cancel hp0 (ENNReal.natCast_ne_top p), one_div]
  rw [prEvent_affine_pair m' m t' t (Ne.symm hm), hmarg, sq, ENNReal.mul_inv (by simp) (by simp)]

/-! ## Conditioning -/

/- gap(pvcgen, 2026-12-08): a uniform draw conditioned on landing in `s` is uniform on `s`.
`pvcgen` evaluates both sides. Missing: the cancellation `s.card * (s.card)⁻¹ = 1` in `ℝ≥0∞`,
which needs `s.card ≠ 0` from `a ∈ s`. No rule: this is arithmetic. -/
example {α : Type} [SampleableType α] [Fintype α] (s : Finset α) (a : α) (ha : a ∈ s) :
    Pr{let x ← $ᵗ α}[x = a ∧ x ∈ s] = Pr{let x ← $ᵗ α}[x ∈ s] * (s.card : ℝ≥0∞)⁻¹ := by
  fail_if_success (pvcgen; done)
  pvcgen
  have hs : (s.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr ⟨a, ha⟩).ne'
  rw [ENNReal.div_eq_inv_mul, mul_assoc, ENNReal.mul_inv_cancel hs (ENNReal.natCast_ne_top _),
    mul_one]

/-- Draw up to `n` times, stopping at the first element of `s`. -/
def sampleIn {α : Type} [SampleableType α] [DecidableEq α] (s : Finset α) :
    ℕ → ProbComp (Option α)
  | 0 => pure none
  | n + 1 => do
      let x ← $ᵗ α
      if x ∈ s then pure (some x) else sampleIn s n

/- gap(pvcgen, 2026-12-08): a sampler that retries until it lands in `s` returns any two elements
of `s` with the same probability. `pvcgen` unfolds one step and uses the induction hypothesis.
Missing: matching the two sums over the draw by the swap of `a` and `b`, which fixes `s` and
preserves the uniform law; `pvcgen` reindexes only along a bijection that the summand applies.
Rule: `C_TRANSF`. -/
example {α : Type} [SampleableType α] [DecidableEq α] (s : Finset α) (n : ℕ) (a b : α)
    (ha : a ∈ s) (hb : b ∈ s) :
    Pr{let o ← sampleIn s n}[o = some a] = Pr{let o ← sampleIn s n}[o = some b] := by
  fail_if_success (pvcgen; done)
  rcases eq_or_ne a b with rfl | hab
  · rfl
  induction n with
  | zero => simp only [sampleIn]; pvcgen
  | succ n ih =>
    simp only [sampleIn]
    pvcgen
    congr 1
    rw [← (Equiv.swap a b).tsum_eq]
    congr 1
    funext x
    by_cases hxa : x = a
    · subst hxa
      simp [Equiv.swap_apply_left, ha, hb, hab, Ne.symm hab]
    · by_cases hxb : x = b
      · subst hxb
        simp [Equiv.swap_apply_right, ha, hb]
      · simp [Equiv.swap_apply_of_ne_of_ne hxa hxb, hxa, hxb]

/-- Given a fair coin, two runs that depend only on the coin are independent. -/
example {β γ : Type} (f : Bool → ProbComp β) (g : Bool → ProbComp γ) (q : β → Prop)
    (r : γ → Prop) :
    Pr{let b ← $ᵗ Bool; let x ← f b; let y ← g b}[q x ∧ r y] =
      (Pr{let x ← f true}[q x] * Pr{let y ← g true}[r y] +
        Pr{let x ← f false}[q x] * Pr{let y ← g false}[r y]) / 2 := by
  pvcgen

/-! ## Framing -/

/-- A draw that the rest of the program ignores frames across it, and an event on it factors out. -/
example {α σ β : Type} [SampleableType α] [Fintype α] (a : α) (mx : ProbComp σ)
    (c : σ → ProbComp β) (q : β → Prop) :
    Pr{let k ← $ᵗ α; let s ← mx; let y ← c s}[k = a ∧ q y] =
      (Fintype.card α : ℝ≥0∞)⁻¹ * Pr{let s ← mx; let y ← c s}[q y] := by
  pvcgen

/-! ## Fresh random-oracle answers -/

/- gap(pvcgen, 2026-12-08): the answer of a random oracle at a point that the earlier run never
queried is uniform and independent of that run. Missing: using the freshness hypothesis, a support
invariant of the earlier stateful run, under the expectation (`wp_congr_of_support`); then a case
split on the event of the earlier output, without which the size of the answer type stays
`Fintype.card ((D →ₒ R).Range t)`. Rule: `WP_ST_FRAME`, with freshness as a sure assertion. -/
example {D R α : Type} [DecidableEq D] [SampleableType R] [Fintype R]
    (oa : OracleComp (D →ₒ R) α) (t : D) (v : R) (p : α → Prop)
    (h : ∀ z ∈ support ((simulateQ (D →ₒ R).randomOracle oa).run ∅), z.2 t = none) :
    Pr{let z ← (simulateQ (D →ₒ R).randomOracle
      (do let x ← oa; let u ← query (spec := D →ₒ R) t; pure (x, u))).run' ∅}[p z.1 ∧ z.2 = v] =
      Pr{let x ← (simulateQ (D →ₒ R).randomOracle oa).run' ∅}[p x] *
        (Fintype.card R : ℝ≥0∞)⁻¹ := by
  fail_if_success (pvcgen; done)
  pvcgen
  rw [prEvent_eq_wp_propInd, ← wp_const_mul]
  apply wp_congr_of_support
  rintro ⟨x, c⟩ hz
  rw [h x c hz]
  pvcgen
  by_cases hp : p x <;> simp only [hp, ite_true, ite_false, ite_self] <;> pvcgen

/- gap(pvcgen, 2026-12-08): answers at two distinct fresh points are independent and uniform.
Missing: `pvcgen` resolves the second lookup only from `t' ≠ t`, the orientation of
`QueryCache.cacheQuery_of_ne`; it stops before the two answer draws, which a second call
evaluates; and collapsing the point indicator over `R`, which has no `DecidableEq`, needs
`classical`. No rule: these are steps of `pvcgen` itself. -/
example {D R : Type} [DecidableEq D] [SampleableType R] [Fintype R] (t t' : D) (ht : t ≠ t')
    (v v' : R) :
    Pr{let z ← (simulateQ (D →ₒ R).randomOracle
      (do let u ← query (spec := D →ₒ R) t; let w ← query (spec := D →ₒ R) t'
          pure (u, w))).run' ∅}[z.1 = v ∧ z.2 = v'] =
      ((Fintype.card R : ℝ≥0∞) ^ 2)⁻¹ := by
  fail_if_success (pvcgen; done)
  have ht' : t' ≠ t := Ne.symm ht
  pvcgen
  pvcgen
  classical
  simp [OracleSpec.Range, ite_div, ENNReal.div_eq_inv_mul, ENNReal.mul_inv, Finset.sum_ite_eq']

end VCVioTest.ProgramLogic.NorthStar.Independence
