/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import Mathlib.Algebra.MvPolynomial.Degrees
public import VCVio.CryptoFoundations.HardnessAssumptions.DiffieHellman
public import VCVio.OracleComp.SimSemantics.StateT.Basic
public import VCVio.OracleComp.SimSemantics.Append
public import VCVio.CryptoFoundations.HardnessAssumptions.DiscreteLogRelation.Algebra
public import VCVio.CryptoFoundations.HardnessAssumptions.DiscreteLogRelation.RandomOracle
import VCVio.OracleComp.Constructions.SampleableType.SchwartzZippel

/-!
# The discrete-log relation problem

An adversary receives independently uniform multiples of a generator over a finite index type
and seeks a nonzero vector of coefficients whose linear combination vanishes. Programming each
basis element as `x i • g + y i • Z` gives a reduction to discrete logarithm with additive loss
`1 / |F|`. The index type carries an enumeration (`FinEnum`), so the experiment and the
reduction sample their bases executably.

The adversary is an `OracleComp spec` computation, and the experiment runs it with a handler
`impl : QueryImpl spec (StateT σ ProbComp)` from an initial state `s`. The handler and state do
not depend on the basis. The adversary may therefore share oracles, such as a random-oracle
cache, with a surrounding computation. `plainExperiment` is the case of an adversary that only
samples uniform values. Its generic-group bound is
`DiscreteLogRelation.plainExperiment_ofGeneric_le`.

## Main definitions

* `DiscreteLogRelation.Adversary F G ι spec`: given a basis `ι → G`, compute coefficients
  `ι → F` with access to the oracles in `spec`.
* `DiscreteLogRelation.experiment`: the relation-finding experiment.
* `DiscreteLogRelation.reduction`: the discrete-logarithm solver built from a relation finder.
* `DiscreteLogRelation.plainExperiment`, `DiscreteLogRelation.plainReduction`: the experiment and
  reduction for an adversary in `ProbComp`.

## Main statements

* `DiscreteLogRelation.experiment_le`: relation-finding success is at most the DLog success of
  `reduction` plus `1 / |F|`.
* `DiscreteLogRelation.prEvent_sum_mul_eq_zero_le`: a fixed nonzero coefficient vector has zero
  scalar product with a uniform vector with probability at most `1 / |F|`.
* `DiscreteLogRelation.queryBasis_empty_evalDistEq_scalar`: querying a fresh random oracle at
  distinct labels gives the basis distribution of `experiment` when `a ↦ a • g` is a bijection
  from `F` onto `G`.

## References

* J. Jaeger, S. Tessaro, *Expected-Time Cryptography: Generic Techniques and Applications to
  Concrete Soundness*, TCC 2020, https://eprint.iacr.org/2020/1213, Lemma 3.
* `DiscreteLogRelation.experiment_le` is the oracle-computation form of ironwood
  `Zcash/Common/RelationProbabilityCoins.lean`.
-/

public section

open OracleComp OracleSpec
open scoped ENNReal

namespace DiscreteLogRelation

variable {F G ι κ σ : Type} {spec : OracleSpec κ}

/-- A relation adversary receives a basis `ι → G` and computes, with access to the oracles in
`spec`, a coefficient vector `ι → F` for it. -/
abbrev Adversary (F G ι : Type) (spec : OracleSpec κ) :=
  (ι → G) → OracleComp spec (ι → F)

/-- The discrete-log relation experiment. It samples a uniform `x : ι → F`, gives the adversary
the basis `fun i => x i • g`, and runs it with the handler `impl` from state `s`. It returns
`true` when the adversary's coefficients `a` are nonzero and `∑ i, a i • (x i • g) = 0`. The
success probability is `Pr[experiment impl s g A = true]`. -/
@[expose] def experiment [FinEnum ι]
    [Semiring F] [DecidableEq F] [SampleableType F]
    [AddCommMonoid G] [Module F G] [DecidableEq G]
    (impl : QueryImpl spec (StateT σ ProbComp)) (s : σ)
    (g : G) (A : Adversary F G ι spec) : ProbComp Bool := do
  let x ← $ᵗ (ι → F)
  let a ← (simulateQ impl (A (fun i => x i • g))).run' s
  return decide (a ≠ 0 ∧ ∑ i, a i • (x i • g) = 0)

/-- The discrete-logarithm solver built from a relation adversary. On input `(g, Z)` it samples
uniform `x, y : ι → F`, runs the adversary on the basis `fun i => x i • g + y i • Z`, and receives
coefficients `a`. It returns `-(∑ i, a i * x i) / (∑ i, a i * y i)` when the denominator is
nonzero, and `0` otherwise. If `Z = z • g` with `g ≠ 0` and `a` is a relation on this basis,
then `(∑ i, a i * x i) + z * (∑ i, a i * y i) = 0`, and the returned quotient is `z` whenever its
denominator is nonzero. -/
@[expose] def reduction [FinEnum ι]
    [Field F] [DecidableEq F] [SampleableType F]
    [AddCommMonoid G] [Module F G]
    (impl : QueryImpl spec (StateT σ ProbComp)) (s : σ)
    (A : Adversary F G ι spec) : DiffieHellman.DLogAdversary F G := fun g Z => do
  let x ← $ᵗ (ι → F)
  let y ← $ᵗ (ι → F)
  let a ← (simulateQ impl (A (fun i => x i • g + y i • Z))).run' s
  return if ∑ i, a i * y i ≠ 0 then -(∑ i, a i * x i) / (∑ i, a i * y i) else 0

/-- The handler for an adversary with private coins and no other oracles. It answers each
`unifSpec` query by the same uniform sampling in `ProbComp`, keeps the trivial state `Unit`, and
has no queries to answer for `emptySpec`. -/
abbrev plainImpl : QueryImpl (unifSpec + emptySpec) (StateT Unit ProbComp) :=
  QueryImpl.ofLift unifSpec (StateT Unit ProbComp) +
    (⟨fun t => PEmpty.elim t⟩ : QueryImpl emptySpec (StateT Unit ProbComp))

/-- Regard a probabilistic finder as a finder with private coins and no auxiliary oracles. -/
@[expose] def plainAdversary (A : Adversary F G ι unifSpec) :
    Adversary F G ι (unifSpec + emptySpec) := fun basis => liftM (A basis)

/-- The plain experiment is the shared experiment with the empty auxiliary specification. -/
abbrev plainExperiment [FinEnum ι] [Semiring F] [DecidableEq F]
    [SampleableType F] [AddCommMonoid G] [Module F G] [DecidableEq G]
    (g : G) (A : Adversary F G ι unifSpec) : ProbComp Bool :=
  experiment plainImpl () g (plainAdversary A)

/-- The plain reduction is the shared reduction with the empty auxiliary specification. -/
abbrev plainReduction [FinEnum ι] [Field F] [DecidableEq F]
    [SampleableType F] [AddCommMonoid G] [Module F G]
    (A : Adversary F G ι unifSpec) : DiffieHellman.DLogAdversary F G :=
  reduction plainImpl () (plainAdversary A)

/-- Unfolding the plain experiment selects the empty auxiliary specification and unit state. -/
theorem plainExperiment_eq [FinEnum ι] [Semiring F] [DecidableEq F]
    [SampleableType F] [AddCommMonoid G] [Module F G] [DecidableEq G]
    (g : G) (A : Adversary F G ι unifSpec) :
    plainExperiment g A = experiment plainImpl () g (plainAdversary A) := rfl

/-- Interpreting private coins under the empty auxiliary implementation preserves the program. -/
@[simp] theorem map_run_plainImpl {α : Type} (oa : ProbComp α) :
    Prod.fst <$> (simulateQ plainImpl
      (liftM oa : OracleComp (unifSpec + emptySpec) α)).run () = oa := by
  change (simulateQ plainImpl (liftM oa)).run' () = oa
  rw [QueryImpl.simulateQ_add_liftM_left]
  apply StateT_run'_simulateQ_eq_self
  intro t s
  rfl

/-- At a generating base, uniform generator-oracle outputs are uniform scalar multiples.
This connects generator-oracle setup with the sampling used by `experiment`. -/
theorem queryBasis_empty_evalDistEq_scalar [FinEnum ι]
    [DecidableEq κ] [Field F] [SampleableType F] [SampleableType G]
    [AddCommGroup G] [Module F G]
    (labels : ι → κ) (hinj : Function.Injective labels)
    (g : G) (hg : Function.Bijective (· • g : F → G)) :
    (simulateQ randomOracle (queryBasis (G := G) labels)).run' ∅ =ᵈ
      ((fun x i => x i • g) <$> ($ᵗ (ι → F))) := by
  classical
  refine (queryBasis_empty_evalDistEq_uniform labels hinj).trans
    (SampleableType.map_uniformSample_evalDistEq_of_bijective ?_).symm
  constructor
  · intro x y he
    funext i
    exact hg.injective (congrFun he i)
  · intro basis
    exact ⟨fun i => (hg.surjective (basis i)).choose,
      funext fun i => (hg.surjective (basis i)).choose_spec⟩

/-- A linear combination of distinct polynomial variables has total degree at most one. -/
theorem totalDegree_sum_C_mul_X_le_one [CommSemiring F] [Nontrivial F]
    {ι : Type*} [Fintype ι]
    (a : ι → F) :
    (∑ i, MvPolynomial.C (a i) * MvPolynomial.X i).totalDegree ≤ 1 := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i _
  exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)

/-- A nonzero coefficient vector defines a nonzero linear combination of polynomial variables. -/
theorem sum_C_mul_X_ne_zero [CommSemiring F] {ι : Type*} [Fintype ι]
    (a : ι → F) (ha : a ≠ 0) :
    (∑ i, MvPolynomial.C (a i) * MvPolynomial.X i) ≠ 0 := by
  classical
  intro h
  apply ha
  funext i
  have he := congrArg (MvPolynomial.eval (Pi.single i 1)) h
  simpa [Pi.single_apply, mul_ite] using he

/-- A nonzero coefficient vector has vanishing scalar product with a uniformly sampled vector
over a finite field with probability at most the reciprocal of the field cardinality. -/
theorem prEvent_sum_mul_eq_zero_le [Fintype ι]
    [Field F] [Fintype F] [SampleableType (ι → F)]
    (a : ι → F) (ha : a ≠ 0) :
    Pr{let y ← $ᵗ (ι → F)}[∑ i, a i * y i = 0] ≤
      (1 : ℝ≥0∞) / Fintype.card F := by
  classical
  let p : MvPolynomial ι F := ∑ i, MvPolynomial.C (a i) * MvPolynomial.X i
  simpa [p] using prEvent_eval_eq_zero_univ_le_div p
    (sum_C_mul_X_ne_zero a ha) (totalDegree_sum_C_mul_X_le_one a)

private theorem programmed_eq [Field F] [SampleableType (ι → F)]
    [AddCommGroup G] [Module F G] (g : G) (A : Adversary F G ι unifSpec) (z : F) :
    (do
      let x ← $ᵗ (ι → F)
      let y ← $ᵗ (ι → F)
      let a ← A (fun i => x i • g + y i • (z • g))
      pure (x, y, a)) =ᵈ
    (do
      let t ← $ᵗ (ι → F)
      let a ← A (fun i => t i • g)
      let y ← $ᵗ (ι → F)
      pure ((fun i => t i - y i * z), y, a)) := by
  let f := fun (x y : ι → F) => do
    let a ← A (fun i => x i • g + y i • (z • g))
    (pure (x, y, a) : ProbComp _)
  let k := fun (t y : ι → F) => do
    let a ← A (fun i => t i • g)
    (pure ((fun i => t i - y i * z), y, a) : ProbComp _)
  have hshift (y : ι → F) :
      (($ᵗ (ι → F)) >>= fun x => f x y) =ᵈ
        (($ᵗ (ι → F)) >>= fun t => k t y) := by
    have hb : Function.Bijective (fun t : ι → F => fun i => t i - y i * z) := by
      constructor
      · intro t u h
        funext i
        exact (sub_left_inj).mp (congrFun h i)
      · intro x
        exact ⟨fun i => x i + y i * z, by funext i; simp⟩
    have h := (SampleableType.map_uniformSample_evalDistEq_of_bijective hb).bind_left
      (fun x => f x y)
    simpa only [f, k, bind_map_left, smul_smul, ← add_smul, sub_add_cancel] using h.symm
  exact (OracleComp.EvalDistEq.bind_bind_swap _ _ f).trans
    ((EvalDistEq.bind_right _ hshift).trans
      ((OracleComp.EvalDistEq.bind_bind_swap _ _ (fun y t => k t y)).trans
        (EvalDistEq.bind_right _ (fun t => OracleComp.EvalDistEq.bind_bind_swap
          ($ᵗ (ι → F)) (A (fun i => t i • g))
          (fun y a => pure ((fun i => t i - y i * z), y, a))))))

/-- Relation finding reduces to discrete logarithm with additive loss `1 / |F|`: for any nonzero
generator `g`, the probability that `experiment impl s g A` returns `true` is at most the DLog
success probability of `reduction impl s A` plus `1 / |F|`. The bound includes an empty index
type `ι`. Since the handler and initial state are fixed independently of the basis, the finder
can share an oracle cache with the computation from which it is extracted. In the proof, the hidden
mask `y` is sampled independently after the adversary's output. -/
theorem experiment_le [FinEnum ι]
    [Field F] [Fintype F] [DecidableEq F] [SampleableType F]
    [AddCommGroup G] [Module F G] [DecidableEq G]
    (impl : QueryImpl spec (StateT σ ProbComp)) (s : σ)
    (g : G) (hg : g ≠ 0) (A : Adversary F G ι spec) :
    Pr{let b ← experiment impl s g A}[b = true] ≤
      Pr{let b ← DiffieHellman.dlogExperiment g (reduction impl s A)}[b = true] +
        1 / Fintype.card F := by
  let R : ProbComp (F × (ι → F) × (ι → F) × (ι → F)) := do
    let z ← $ᵗ F
    let t ← $ᵗ (ι → F)
    let a ← (simulateQ impl (A (fun i => t i • g))).run' s
    let y ← $ᵗ (ι → F)
    pure (z, t, y, a)
  let win := fun w : F × (ι → F) × (ι → F) × (ι → F) =>
    w.2.2.2 ≠ 0 ∧ ∑ i, w.2.2.2 i * w.2.1 i = 0
  let success := fun w : F × (ι → F) × (ι → F) × (ι → F) =>
    (if ∑ i, w.2.2.2 i * w.2.2.1 i ≠ 0 then
      -(∑ i, w.2.2.2 i * (w.2.1 i - w.2.2.1 i * w.1)) /
        (∑ i, w.2.2.2 i * w.2.2.1 i) else 0) = w.1
  have hgroup (t a : ι → F) :
      (∑ i, a i • (t i • g) = 0) ↔ ∑ i, a i * t i = 0 := by
    rw [show (∑ i, a i • (t i • g)) = (∑ i, a i * t i) • g by
      simp only [smul_smul, Finset.sum_smul]]
    exact ⟨fun h => smul_left_injective F hg (h.trans (zero_smul F g).symm),
      fun h => by rw [h, zero_smul]⟩
  have hw : Pr{let w ← R}[win w] = Pr{let b ← experiment impl s g A}[b = true] := by
    simp only [R, win, experiment, prEvent_norm, decide_eq_true_eq, hgroup]
    simp only [← bind_pure_comp, OracleComp.prEvent_bind_const]
    apply prEvent_bind_congr_of_support
    intro t _
    apply prEvent_bind_congr_of_support
    intro a _
    exact OracleComp.prEvent_bind_const _ _
  have hs : Pr{let w ← R}[success w] =
      Pr{let b ← DiffieHellman.dlogExperiment g (reduction impl s A)}[b = true] := by
    simp only [R, success, DiffieHellman.dlogExperiment, reduction, prEvent_norm,
      decide_eq_true_eq]
    apply prEvent_bind_congr_of_support
    intro z _
    have h := (programmed_eq g
      (fun basis => (simulateQ impl (A basis)).run' s) z).prEvent_eq (fun w =>
      (if ∑ i, w.2.2 i * w.2.1 i ≠ 0 then
        -(∑ i, w.2.2 i * w.1 i) / (∑ i, w.2.2 i * w.2.1 i) else 0) = z)
    simpa only [prEvent_norm] using h.symm
  have hextract (z : F) (t y a : ι → F) (ht : ∑ i, a i * t i = 0)
      (hy : ∑ i, a i * y i ≠ 0) :
      -(∑ i, a i * (t i - y i * z)) / (∑ i, a i * y i) = z := by
    rw [show (∑ i, a i * (t i - y i * z)) =
      (∑ i, a i * t i) - (∑ i, a i * y i) * z by
        simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, mul_assoc]]
    rw [ht, zero_sub, neg_neg, mul_div_cancel_left₀ _ hy]
  have hb : Pr{let w ← R}[win w ∧ ¬ success w] ≤
      (1 : ℝ≥0∞) / Fintype.card F := by
    have bind_le {α : Type} (mx : ProbComp α) (f : α → ProbComp Prop)
        (h : ∀ x, prEvent (f x) ≤ (1 : ℝ≥0∞) / Fintype.card F) :
        prEvent (mx >>= f) ≤ (1 : ℝ≥0∞) / Fintype.card F := by
      simpa only [id_map] using prEvent_bind_le_of_forall_le mx f id
        (fun x => by simpa only [id_map] using h x)
    simp only [R, prEvent_norm]
    apply bind_le
    intro z
    apply bind_le
    intro t
    apply bind_le
    intro a
    by_cases ha : a = 0
    · simp [win, ha]
    · refine (prEvent_mono ($ᵗ (ι → F) : ProbComp _)
        (fun y => win (z, t, y, a) ∧ ¬ success (z, t, y, a))
        (fun y => ∑ i, a i * y i = 0) ?_).trans (prEvent_sum_mul_eq_zero_le a ha)
      intro y h
      by_contra hy
      exact h.2 (by simpa only [success, ite_eq_left hy] using hextract z t y a h.1.2 hy)
  rw [← hw, ← hs]
  exact (prEvent_le_prEvent_add_prEvent_and_not R win success).trans (add_le_add le_rfl hb)

end DiscreteLogRelation
