/-
Copyright (c) 2024 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma, Quang Dao
-/

module
public import VCVio.CryptoFoundations.HardnessAssumptions.HardRelation
public import VCVio.CryptoFoundations.SecExp.Measure
public import VCVio.OracleComp.QueryTracking.QueryBound
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import VCVio.OracleComp.ProbComp.Basic
public import VCVio.OracleComp.Constructions.UniformFinMeasure

/-!
# Discrete Logarithm Assumptions (DLog / CDH / DDH)

This file defines the discrete logarithm (DLog), computational Diffie–Hellman (CDH) and
decisional Diffie–Hellman (DDH) problems in a group `G` with scalars in a field `F`, and the
standard reductions between them. Each problem is a `ProbComp Bool` experiment that samples
uniform scalars, gives the adversary multiples of a fixed generator `g`, and returns whether the
adversary wins. A hardness assumption is a bound on the success probability or the advantage of
every adversary in a chosen class; the file states no such bound itself.

- **DLog**: given `(g, x • g)`, find `x`.
- **CDH**: given `(g, a • g, b • g)`, find `(a * b) • g`.
- **DDH**: distinguish `(g, a • g, b • g, (a * b) • g)` from `(g, a • g, b • g, c • g)`.

The reductions turn a DLog solver into a CDH solver and a CDH solver into a DDH distinguisher.
The theorems bound the loss of each step. The step from CDH to DDH assumes that `a ↦ a • g` is a
bijection from `F` onto `G`.

The generic-group bounds for these problems are `GroupModel.dlogExperiment_ofGeneric_le`,
`GroupModel.cdhExperiment_ofGeneric_le` and `GroupModel.ddhAdvantage_ofGeneric_le`.

## Main definitions

* `DiffieHellman.dlogExperiment`: the DLog experiment.
* `DiffieHellman.cdhExperiment`: the CDH experiment.
* `DiffieHellman.ddhRealExperiment`, `DiffieHellman.ddhRandomExperiment`: the DDH experiments on a
  real Diffie–Hellman tuple and on a tuple with an independent fourth element.
* `DiffieHellman.ddhAdvantage`: `|Pr[real = true] - Pr[random = true]|` for these experiments.
* `DiffieHellman.ddhGame`: the single DDH game with a hidden bit.
* `DiffieHellman.cdhToDDHReduction`, `DiffieHellman.dlogToCDHReduction`,
  `DiffieHellman.dlogToDDHReduction`: the adversary maps of the standard reductions.
* `DiffieHellman.dlogGenerable`: the discrete-log relation `sk • g = pk` as a
  `GenerableRelation`.
* `DiffieHellman.NondegenerateGenerator g`: `g` generates the finite group `G`.

## Main statements

* `DiffieHellman.boolBias_evalDist_ddhGame`: the Boolean bias of `ddhGame` is `ddhAdvantage`.
* `DiffieHellman.cdhSuccess_le_uniform_add_ddhAdvantage`: CDH success is at most
  `1 / |F|` plus the DDH advantage of `cdhToDDHReduction`.
* `DiffieHellman.dlogSuccess_sq_le_cdhSuccess_dlogToCDHReduction`: the square of DLog success is
  at most the CDH success of `dlogToCDHReduction`.
* `DiffieHellman.dlogSuccess_sq_le_uniform_add_ddhAdvantage`: the square of DLog success is at
  most `1 / |F|` plus the DDH advantage of `dlogToDDHReduction`.

## Notation

The file writes the group additively, as for elliptic curves:

| Textbook (multiplicative) | This file (additive / EC-style) |
|---|---|
| `g^a`                     | `a • g`                         |
| `g^a · g^b = g^{a+b}`    | `a • g + b • g = (a + b) • g`  |
| `(g^a)^b = g^{ab}`       | `b • (a • g) = (b * a) • g`    |

## Implementation notes

A cyclic group is modelled by:
- `F`: the scalar field (exponents), e.g. `ZMod p` for a prime-order group;
- `G`: the group of elements (e.g. elliptic curve points), with `[AddCommGroup G]`;
- `Module F G`: scalar multiplication `a • g` (`g^a` in multiplicative notation);
- `g : G`: a fixed generator (a public system parameter).

The experiments sample only scalars in `F`, never elements of `G`. They are therefore defined
for any `Module F G`, whether or not `g` generates `G`.
-/

@[expose] public section


open OracleComp OracleSpec ENNReal

namespace DiffieHellman

variable {F : Type} [Field F]
variable {G : Type} [AddCommGroup G] [Module F G]

/-! ## DLog (Discrete Logarithm) -/

/-- A DLog adversary receives a generator and a group element, and tries to find the
discrete logarithm (scalar). -/
def DLogAdversary (F G : Type) := G → G → ProbComp F

section DLog

variable [DecidableEq F] [SampleableType F]

/-- The DLog experiment. It samples a uniform scalar `x : F`, gives the adversary
`(g, x • g)`, and returns `true` when the adversary's output `x'` equals `x`. The DLog success
probability of the adversary is `Pr[dlogExperiment g adversary = true]`. -/
def dlogExperiment (g : G) (adversary : DLogAdversary F G) : ProbComp Bool := do
  let x ← $ᵗ F
  let x' ← adversary g (x • g)
  return decide (x' = x)

end DLog

/-! ## CDH (Computational Diffie-Hellman) -/

/-- A CDH adversary receives `(g, a • g, b • g)` and tries to compute `(a * b) • g`.
`_F` is a phantom type parameter for the scalar field, enabling Lean to infer `F`
at call sites of `cdhExperiment`. -/
def CDHAdversary (_F G : Type) := G → G → G → ProbComp G

section CDH

variable [SampleableType F] [DecidableEq G]

/-- The CDH experiment. It samples independent uniform scalars `a, b : F`, gives the adversary
`(g, a • g, b • g)`, and returns `true` when the adversary's output `h : G` equals
`(a * b) • g`. The CDH success probability is `Pr[cdhExperiment g adversary = true]`. -/
def cdhExperiment (g : G) (adversary : CDHAdversary F G) : ProbComp Bool := do
  let a ← $ᵗ F; let b ← $ᵗ F
  let h ← adversary g (a • g) (b • g)
  return decide (h = (a * b) • g)

end CDH

/-! ## DDH (Decisional Diffie-Hellman) -/

/-- A DDH adversary receives `(g, A, B, T)` and guesses whether `T = (a * b) • g`
(real) or `T` is a random group element (random).
`_F` is a phantom type parameter for the scalar field, enabling Lean to infer `F`
at call sites of `ddhGame` and related definitions. -/
def DDHAdversary (_F G : Type) := G → G → G → G → ProbComp Bool

section DDH

variable [SampleableType F]

/-- The DDH game with a hidden bit. It samples uniform scalars `a, b : F` and a uniform bit. If
the bit is `true`, it sets `c = a * b` (the real DH scalar); otherwise it samples `c ← $ᵗ F`
independently. The adversary receives `(g, a • g, b • g, c • g)` and outputs a guess `b'`, and
the game returns `true` when `b'` equals the bit. Its Boolean bias
`|Pr[b' = bit] - Pr[b' ≠ bit]|`, twice the textbook `|Pr[b' = bit] - 1/2|`, equals
`ddhAdvantage` (`boolBias_evalDist_ddhGame`).

The game samples only from the scalar field `F`. It is therefore defined for any `Module F G`,
whether or not `g` generates all of `G`. -/
def ddhGame (g : G) (adversary : DDHAdversary F G) : ProbComp Bool := do
  let a ← $ᵗ F; let b ← $ᵗ F
  let bit ← $ᵗ Bool
  let c ← if bit then pure (a * b) else $ᵗ F
  let b' ← adversary g (a • g) (b • g) (c • g)
  return (bit == b')

/-! ## DDH: real and random experiments -/

/-- The real DDH experiment. It samples independent uniform scalars `a, b : F`, gives the
adversary the Diffie–Hellman tuple `(g, a • g, b • g, (a * b) • g)`, and returns the
adversary's output bit. -/
def ddhRealExperiment (g : G) (adversary : DDHAdversary F G) : ProbComp Bool := do
  let a ← $ᵗ F; let b ← $ᵗ F
  adversary g (a • g) (b • g) ((a * b) • g)

/-- The random DDH experiment. It samples independent uniform scalars `a, b, c : F`, gives the
adversary `(g, a • g, b • g, c • g)`, and returns the adversary's output bit. -/
def ddhRandomExperiment (g : G) (adversary : DDHAdversary F G) : ProbComp Bool := do
  let a ← $ᵗ F; let b ← $ᵗ F; let c ← $ᵗ F
  adversary g (a • g) (b • g) (c • g)

/-- The DDH advantage: the Boolean distance
`|Pr[ddhRealExperiment g adversary = true] - Pr[ddhRandomExperiment g adversary = true]|`
between the real and random DDH experiments. -/
noncomputable def ddhAdvantage (g : G) (adversary : DDHAdversary F G) : ℝ≥0∞ :=
  𝒟[ddhRealExperiment g adversary].boolDist 𝒟[ddhRandomExperiment g adversary]

end DDH

/-! ## Standard reductions among DLog / CDH / DDH -/

section Reductions

variable [DecidableEq G]

/-- Reduction from CDH solving to DDH distinguishing: compute a candidate DH share and compare it
with the target group element. This is the concrete reduction underlying the hardness implication
`DDH ⇒ CDH`. -/
def cdhToDDHReduction (adversary : CDHAdversary F G) : DDHAdversary F G := fun g A B T => do
  let h ← adversary g A B
  return decide (h = T)

/-- Reduction from DLog solving to CDH solving: recover the two exponents separately and rebuild
the shared DH value. This is the concrete reduction underlying `CDH ⇒ DLog`. -/
def dlogToCDHReduction (adversary : DLogAdversary F G) : CDHAdversary F G := fun g A B => do
  let a ← adversary g A
  let b ← adversary g B
  return (a * b) • g

/-- Direct DLog-to-DDH reduction obtained by composing the standard DLog-to-CDH and CDH-to-DDH
reductions. This is the concrete reduction underlying `DDH ⇒ DLog`. -/
def dlogToDDHReduction (adversary : DLogAdversary F G) : DDHAdversary F G :=
  cdhToDDHReduction (F := F) (dlogToCDHReduction (F := F) adversary)

end Reductions

section DDHBranch

variable [SampleableType F]

/-- The DDH game is a uniform-bit branch over the real and random DDH experiments. -/
private lemma evalDist_ddhGame_eq_branch (g : G) (adversary : DDHAdversary F G) :
    𝒟[ddhGame g adversary] =
    𝒟[do
      let bit ← ($ᵗ Bool)
      let z ← if bit then ddhRealExperiment g adversary
               else ddhRandomExperiment g adversary
      pure (bit == z)] := by
  unfold ddhGame
  rw [evalDist_bind_congr_of_support _ _ _ fun a _ => OracleComp.evalDist_bind_bind_swap _ _ _,
    OracleComp.evalDist_bind_bind_swap]
  refine evalDist_bind_congr_of_support _ _ _ fun bit _ => ?_
  cases bit <;> simp [ddhRealExperiment, ddhRandomExperiment]

/-- The Boolean bias of the DDH game is the DDH advantage. -/
theorem boolBias_evalDist_ddhGame (g : G) (adversary : DDHAdversary F G) :
    𝒟[ddhGame g adversary].boolBias = ddhAdvantage g adversary := by
  rw [ddhAdvantage, ← evalDist_boolBias_bind_uniformBool, evalDist_ddhGame_eq_branch]

end DDHBranch

section CDHToDDH

variable [SampleableType F] [DecidableEq G]

/-- In the real DDH experiment, the CDH-to-DDH reduction runs exactly the CDH experiment: it
succeeds when the underlying CDH adversary computes the correct shared DH value. -/
theorem ddhRealExperiment_cdhToDDHReduction_eq_cdhExperiment (g : G)
    (adversary : CDHAdversary F G) :
    ddhRealExperiment g (cdhToDDHReduction (F := F) adversary) = cdhExperiment g adversary :=
  rfl

/-- In the random DDH experiment, the CDH-to-DDH reduction outputs `true` with probability
exactly `1 / |F|`. The CDH adversary's output does not depend on `c`, and since `a ↦ a • g` is a
bijection from `F` onto all of `G`, the uniform element `c • g` equals that output with
probability `1 / |F|`. -/
theorem evalDist_ddhRandomExperiment_cdhToDDHReduction_true
    [Fintype F] (g : G) (hg : Function.Bijective (· • g : F → G))
    (adversary : CDHAdversary F G) :
    𝒟[ddhRandomExperiment g (cdhToDDHReduction (F := F) adversary)] {true} =
      (Fintype.card F : ℝ≥0∞)⁻¹ := by
  rw [← prEvent_eq_evalDist_singleton _ true]
  simp only [ddhRandomExperiment, cdhToDDHReduction]
  refine prEvent_bind_eq_of_forall_eq _ (prEvent_true_eq_one _) _ _ fun a => ?_
  refine prEvent_bind_eq_of_forall_eq _ (prEvent_true_eq_one _) _ _ fun b => ?_
  rw [prEvent_eq_evalDist_singleton, OracleComp.evalDist_bind_bind_swap,
    ← prEvent_eq_evalDist_singleton]
  refine prEvent_bind_eq_of_forall_eq _ (prEvent_true_eq_one _) _ _ fun h => ?_
  obtain ⟨c₀, rfl⟩ := hg.surjective h
  simp only [prEvent_norm, decide_eq_true_eq]
  rw [prEvent_congr _ _ (· = c₀) fun c => ⟨fun h => (hg.injective h).symm, fun h => h ▸ rfl⟩]
  exact SampleableType.prEvent_uniformSample_eq_singleton c₀

/-- Concrete form of the hardness implication `DDH ⇒ CDH`: when `a ↦ a • g` is a bijection from
`F` onto `G`, a CDH solver succeeds with probability at most `1 / |F|` plus the DDH advantage of
`cdhToDDHReduction adversary`. -/
theorem cdhSuccess_le_uniform_add_ddhAdvantage
    [Fintype F] (g : G) (hg : Function.Bijective (· • g : F → G))
    (adversary : CDHAdversary F G) :
    𝒟[cdhExperiment g adversary] {true} ≤
      (Fintype.card F : ℝ≥0∞)⁻¹ + ddhAdvantage g (cdhToDDHReduction (F := F) adversary) := by
  have h := MeasureTheory.Measure.apply_true_le_add_boolDist
    𝒟[ddhRealExperiment g (cdhToDDHReduction (F := F) adversary)]
    𝒟[ddhRandomExperiment g (cdhToDDHReduction (F := F) adversary)]
  rwa [evalDist_ddhRandomExperiment_cdhToDDHReduction_true g hg adversary,
    ddhRealExperiment_cdhToDDHReduction_eq_cdhExperiment] at h

end CDHToDDH

section DLogToCDH

variable [SampleableType F] [DecidableEq F] [DecidableEq G]

/-- Concrete form of the hardness implication `CDH ⇒ DLog`: if a DLog adversary succeeds with
probability `p`, the induced CDH adversary succeeds with probability at least `p^2`. Two
independent DLog attempts that both succeed recover the shared DH value. -/
theorem dlogSuccess_sq_le_cdhSuccess_dlogToCDHReduction
    (g : G) (adversary : DLogAdversary F G) :
    𝒟[dlogExperiment g adversary] {true} ^ 2 ≤
      𝒟[cdhExperiment g (dlogToCDHReduction (F := F) adversary)] {true} := by
  let attempt : ProbComp (F × F) := do
    let x ← $ᵗ F
    let x' ← adversary g (x • g)
    return (x, x')
  let pairs : ProbComp ((F × F) × F × F) := do
    let z₁ ← attempt
    let z₂ ← attempt
    return (z₁, z₂)
  have hdlog : 𝒟[dlogExperiment g adversary] {true} = Pr{let z ← attempt}[z.2 = z.1] := by
    rw [← prEvent_eq_evalDist_singleton _ true]
    simp only [dlogExperiment, attempt, prEvent_norm, decide_eq_true_eq]
  have hcdh : Pr{let w ← pairs}[(w.1.2 * w.2.2) • g = (w.1.1 * w.2.1) • g] =
      𝒟[cdhExperiment g (dlogToCDHReduction (F := F) adversary)] {true} := by
    rw [← prEvent_eq_evalDist_singleton _ true]
    simp only [pairs, attempt, cdhExperiment, dlogToCDHReduction, prEvent_norm,
      decide_eq_true_eq, prEvent_def]
    refine congrArg (fun μ : MeasureTheory.Measure Prop => μ {True}) ?_
    refine evalDist_bind_congr_of_support _ _ _ fun a _ => ?_
    exact OracleComp.evalDist_bind_bind_swap _ _ _
  calc 𝒟[dlogExperiment g adversary] {true} ^ 2
      = Pr{let z ← attempt}[z.2 = z.1] * Pr{let z ← attempt}[z.2 = z.1] := by rw [hdlog, sq]
    _ = Pr{let w ← pairs}[w.1.2 = w.1.1 ∧ w.2.2 = w.2.1] := by
        rw [← prEvent_bind_bind_and]
        simp only [pairs, attempt, prEvent_norm]
    _ ≤ Pr{let w ← pairs}[(w.1.2 * w.2.2) • g = (w.1.1 * w.2.1) • g] :=
        prEvent_mono _ _ _ fun w ⟨h₁, h₂⟩ => by rw [h₁, h₂]
    _ = _ := hcdh

/-- Concrete form of the hardness implication `DDH ⇒ DLog`: when `a ↦ a • g` is a bijection from
`F` onto `G`, the square of a DLog solver's success probability is at most `1 / |F|` plus the DDH
advantage of `dlogToDDHReduction adversary`. It composes the two previous bounds. -/
theorem dlogSuccess_sq_le_uniform_add_ddhAdvantage
    [Fintype F] (g : G) (hg : Function.Bijective (· • g : F → G))
    (adversary : DLogAdversary F G) :
    𝒟[dlogExperiment g adversary] {true} ^ 2 ≤
      (Fintype.card F : ℝ≥0∞)⁻¹ + ddhAdvantage g (dlogToDDHReduction (F := F) adversary) :=
  (dlogSuccess_sq_le_cdhSuccess_dlogToCDHReduction g adversary).trans
    (cdhSuccess_le_uniform_add_ddhAdvantage g hg (dlogToCDHReduction (F := F) adversary))

end DLogToCDH

/-! ## Generable relation for discrete log -/

section DLogGenerable

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [SampleableType F]
variable {G : Type} [AddCommGroup G] [Module F G] [Fintype G] [SampleableType G] [DecidableEq G]
variable (g : G)

variable (F) in
/-- The discrete-log relation `sk • g = pk` as a `GenerableRelation`: the generator samples
`sk ← $ᵗ F` and returns the public element `sk • g` with its witness `sk`. -/
def dlogGenerable :
    GenerableRelation G F (fun pk sk => decide (sk • g = pk)) where
  gen := do let sk ← $ᵗ F; return (sk • g, sk)
  gen_sound := fun _ _ _ => by grind

end DLogGenerable

/-! ## Cyclic group instantiation helpers -/

section CyclicInstantiation

variable {G : Type} [AddCommGroup G] [Fintype G]

/-- `g` generates the finite group `G`: every element of `G` is `a • g` for some natural number
`a < |G|`. Here `a • g` is the natural-number multiple, written additively like the scalar
multiples of `Module F G`. -/
def NondegenerateGenerator (g : G) : Prop :=
  Function.Surjective fun a : Fin (Fintype.card G) => a.val • g

/-- A nondegenerate generator of a nontrivial group is nonzero. -/
lemma NondegenerateGenerator.ne_zero [Nontrivial G] {g : G}
    (hg : NondegenerateGenerator (G := G) g) : g ≠ 0 := by
  rintro rfl
  obtain ⟨x, hx⟩ := exists_ne (0 : G)
  obtain ⟨a, ha⟩ := hg x
  exact hx (by simpa using ha.symm)

end CyclicInstantiation

end DiffieHellman
