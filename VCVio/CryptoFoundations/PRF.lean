/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import VCVio.CryptoFoundations.SecExp.Measure
public import VCVio.OracleComp.QueryTracking.QueryBound
public import VCVio.OracleComp.Coercions.SubSpec.Basic
public import VCVio.OracleComp.Coercions.SubSpec.Measure
public import VCVio.OracleComp.Support
public import VCVio.OracleComp.ReachableWhen
public import VCVio.OracleComp.SimSemantics.SimulateQ
public import VCVio.OracleComp.EvalDist.Measure
public import VCVio.OracleComp.ProbComp.Basic
public import VCVio.OracleComp.Constructions.UniformFinMeasure
public import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation
public import VCVio.OracleComp.SimSemantics.Append
public import VCVio.EvalDist.IndepProductMeasure
public import VCVio.EvalDist.Monad.UniformTable

/-!
# Pseudorandom Functions (PRFs)

This file defines pseudorandom functions and their security game.

A PRF adversary gets oracle access to uniform sampling plus a function `D → R` and tries to
distinguish the real function `PRF.eval k` (for a random key `k`) from a truly random function
(modeled as a lazy random oracle with consistent responses).

The random function is sampled lazily: a fresh input gets a uniform value and a repeated input
gets the cached one, which has the law of a uniform function `D → R` on every finite run and needs
no distribution on functions. The advantage is the distance `|Pr[real = 1] − Pr[ideal = 1]|` of
the two experiments. Running time is not part of the game: security is stated as a bound by the
advantage of an explicit distinguisher, not by the best advantage of a class of distinguishers
of bounded time.

`u` independently keyed instances, the game `PRF_β` of the leanSeal paper (`fig:games`,
`def:prf`), are the game of one product scheme: the paper's `Adv^prf_u(B)` is
`prfAdvantage (prf.multiKey (Fin u)) B`, since a random oracle on `Fin u × D` is `u` independent
random functions on `D`.

## Main Definitions

- `PRFScheme K D R` — a PRF with key space `K`, domain `D`, and range `R`.
- `PRFAdversary D R` — a distinguisher with oracle access to `D →ₒ R`.
- `prfRealExperiment` — the real experiment (adversary queries `PRF.eval k`).
- `prfIdealExperiment` — the ideal experiment (adversary queries a random oracle).
- `prfAdvantage` — distinguishing advantage.
- `PRFScheme.multiKey` — independent instances of a PRF as one PRF, whose `prfAdvantage` is the
  multi-instance PRF advantage.

## Main Statements

- `prfAdvantage_eq_absDiff` — the advantage as a difference of two probabilities.
- `absDiff_prfRealExperiment_le` — two distinguishers compared in the real world through the
  ideal world.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal MeasureTheory

/-- A pseudorandom function with key space `K`, domain `D`, and range `R`.
Key generation is probabilistic; evaluation is deterministic given a key. -/
structure PRFScheme (K D R : Type) where
  /-- Sample a secret key. -/
  keygen : ProbComp K
  /-- Evaluate the keyed function on an input. -/
  eval : K → D → R

namespace PRFScheme

variable {K D R : Type}

/-- Oracle interface for PRF distinguishers: unrestricted access to uniform sampling plus
oracle access to the candidate function. -/
@[reducible] def PRFOracleSpec (_D R : Type) := unifSpec + (_D →ₒ R)

/-- A PRF adversary gets oracle access to uniform sampling and a function `D → R`,
and outputs a boolean guess (`true` = "real PRF", `false` = "random function"). -/
abbrev PRFAdversary (D R : Type) := OracleComp (PRFOracleSpec D R) Bool

/-- Query the candidate function through the PRF distinguisher interface. Keeping the
dependent sum index behind this concrete-result wrapper gives clients a stable query API. -/
def functionQuery (d : D) : OracleComp (PRFOracleSpec D R) R :=
  (PRFOracleSpec D R).query (Sum.inr d)

/-- `functionQuery d` makes at most one query to the candidate function (the right summand of
`PRFOracleSpec`); uniform-sampling queries are not counted. -/
theorem isQueryBoundP_functionQuery (d : D) :
    IsQueryBoundP (functionQuery (R := R) d) (·.isRight) 1 := by
  simp [functionQuery]

/-- A PRF has uniform key generation when its keygen algorithm is exactly uniform sampling. -/
def UniformKey [SampleableType K] (prf : PRFScheme K D R) : Prop :=
  prf.keygen = ($ᵗ K)

/-- Query implementation for the real PRF experiment. Uniform-sampling queries are handled
by the ambient `unifSpec`; function queries are answered by `prf.eval k`. -/
def prfRealQueryImpl (prf : PRFScheme K D R) (k : K) :
    QueryImpl (PRFOracleSpec D R) ProbComp :=
  let so : QueryImpl (D →ₒ R) ProbComp := ⟨fun d => pure (prf.eval k d)⟩
  unifSpec.passthrough + so

/-- Query implementation for the ideal PRF experiment: the random oracle model handler
`OracleSpec.romImpl`. Uniform-sampling queries are handled by the ambient `unifSpec`; function
queries are answered by a lazy random oracle. -/
def prfIdealQueryImpl [DecidableEq D] [SampleableType R] :
    QueryImpl (PRFOracleSpec D R) (StateT ((D →ₒ R).QueryCache) ProbComp) :=
  (D →ₒ R).romImpl

/-- The real PRF handler answers a function query by evaluating the keyed function. -/
@[simp]
lemma prfRealQueryImpl_apply_inr (prf : PRFScheme K D R) (k : K) (d : D) :
    prf.prfRealQueryImpl k (Sum.inr d) = pure (prf.eval k d) := by
  rw [prfRealQueryImpl, QueryImpl.passthrough_add, QueryImpl.add_apply_inr]

/-- The ideal PRF handler routes a function query to the lazy random oracle. -/
@[simp]
lemma prfIdealQueryImpl_apply_inr [DecidableEq D] [SampleableType R] (d : D) :
    prfIdealQueryImpl (D := D) (R := R) (Sum.inr d) = (D →ₒ R).randomOracle d :=
  OracleSpec.romImpl_apply_inr d

/-- Real PRF experiment: sample a key, let the adversary query `prf.eval k`. -/
def prfRealExperiment (prf : PRFScheme K D R) (adversary : PRFAdversary D R) :
    ProbComp Bool := do
  let k ← prf.keygen
  simulateQ (prfRealQueryImpl prf k) adversary

/-- Ideal PRF experiment: let the adversary query a lazy random oracle
(consistent random function). The oracle caches responses so that
the same input always yields the same output. -/
def prfIdealExperiment [DecidableEq D] [SampleableType R]
    (adversary : PRFAdversary D R) : ProbComp Bool :=
  (simulateQ (prfIdealQueryImpl (D := D) (R := R)) adversary).run' ∅

/-- PRF advantage: how well the adversary distinguishes the real PRF from
a random function. -/
noncomputable def prfAdvantage [DecidableEq D] [SampleableType R]
    (prf : PRFScheme K D R) (adversary : PRFAdversary D R) : ℝ≥0∞ :=
  𝒟[prf.prfRealExperiment adversary].boolDist 𝒟[prfIdealExperiment adversary]

/-- The PRF advantage is the absolute difference of the two experiments' probabilities of
returning `true`. -/
theorem prfAdvantage_eq_absDiff [DecidableEq D] [SampleableType R] (prf : PRFScheme K D R)
    (adversary : PRFAdversary D R) :
    prf.prfAdvantage adversary =
      ENNReal.absDiff (Pr{let b ← prf.prfRealExperiment adversary}[b = true])
        (Pr{let b ← prfIdealExperiment adversary}[b = true]) :=
  boolDist_evalDist_eq_absDiff _ _

/-- **Through the ideal world.** The real experiments of two distinguishers return `true` with
probabilities that differ by at most the two PRF advantages and the difference in the ideal
experiments. -/
theorem absDiff_prfRealExperiment_le [DecidableEq D] [SampleableType R] (prf : PRFScheme K D R)
    (adv₁ adv₂ : PRFAdversary D R) :
    ENNReal.absDiff (Pr{let b ← prf.prfRealExperiment adv₁}[b = true])
        (Pr{let b ← prf.prfRealExperiment adv₂}[b = true]) ≤
      prf.prfAdvantage adv₁ +
        ENNReal.absDiff (Pr{let b ← prfIdealExperiment adv₁}[b = true])
          (Pr{let b ← prfIdealExperiment adv₂}[b = true]) +
        prf.prfAdvantage adv₂ := by
  rw [prfAdvantage_eq_absDiff, prfAdvantage_eq_absDiff,
    ENNReal.absDiff_comm (Pr{let b ← prf.prfRealExperiment adv₂}[b = true])]
  exact (ENNReal.absDiff_triangle _ _ _).trans
    (add_le_add (ENNReal.absDiff_triangle _ _ _) le_rfl)

/-- If the ideal world returns `true` equally often for two distinguishers, their probabilities in
the real world differ by at most the two PRF advantages. -/
theorem absDiff_prfRealExperiment_le_of_ideal_eq [DecidableEq D] [SampleableType R]
    (prf : PRFScheme K D R) (adv₁ adv₂ : PRFAdversary D R)
    (h : Pr{let b ← prfIdealExperiment adv₁}[b = true] =
      Pr{let b ← prfIdealExperiment adv₂}[b = true]) :
    ENNReal.absDiff (Pr{let b ← prf.prfRealExperiment adv₁}[b = true])
        (Pr{let b ← prf.prfRealExperiment adv₂}[b = true]) ≤
      prf.prfAdvantage adv₁ + prf.prfAdvantage adv₂ := by
  simpa [h] using prf.absDiff_prfRealExperiment_le adv₁ adv₂

/-! ## Independent instances

A distinguisher against `u` independently keyed instances of a PRF is a PRF distinguisher against
one product scheme, `PRFScheme.multiKey`, whose input names the instance it is evaluated by. -/

section multiKey

variable (prf : PRFScheme K D R) (U : Type) [Fintype U]

/-- Independent instances of a PRF indexed by a finite type `U`, as one PRF. A key is a family
`ks : U → K` of keys drawn independently by `prf.keygen`, and an input `(i, d)` is evaluated by
instance `i`, as `prf.eval (ks i) d`.

`prfAdvantage (prf.multiKey U)` is the multi-instance PRF advantage. In the real experiment the
distinguisher queries `Fintype.card U` independently keyed instances of `prf`; in the ideal
experiment the lazy random oracle on `U × D` is `Fintype.card U` independent random functions
on `D`, one per instance. -/
noncomputable def multiKey : PRFScheme (U → K) (U × D) R where
  keygen := Fintype.mPi fun _ => prf.keygen
  eval ks x := prf.eval (ks x.1) x.2

lemma multiKey_keygen : (prf.multiKey U).keygen = Fintype.mPi fun _ => prf.keygen := rfl

/-- Instance `i` of the product scheme evaluates `prf` under the key of instance `i`. -/
@[simp]
lemma multiKey_eval (ks : U → K) (i : U) (d : D) :
    (prf.multiKey U).eval ks (i, d) = prf.eval (ks i) d := rfl

/-- The keys of the product scheme are independent keys of `prf`. -/
theorem evalDist_multiKey_keygen [MeasurableSpace K] :
    𝒟[(prf.multiKey U).keygen] = Measure.pi fun _ : U => 𝒟[prf.keygen] := by
  rw [multiKey_keygen]
  exact evalDist_mPi _

/-- For a PRF with uniform keys, the keys of the product scheme are uniform on `U → K`, that is,
independent uniform keys. -/
theorem evalDist_multiKey_keygen_of_uniformKey [SampleableType K] [MeasurableSpace K]
    [MeasurableSingletonClass K] (h : prf.UniformKey) :
    𝒟[(prf.multiKey U).keygen] = ProbabilityTheory.uniformOn Set.univ := by
  rw [multiKey_keygen, h]
  exact evalDist_mPi_const_uniform _ SampleableType.evalDist_uniformSample

/-- For a PRF with uniform keys, overwriting two distinct instances of a key of the product scheme
by a fresh uniform pair of keys leaves its law unchanged, under every continuation. -/
theorem evalDist_uniformSample_bind_multiKey_keygen_update [SampleableType K] [DecidableEq U]
    (h : prf.UniformKey) {γ : Type} [MeasurableSpace γ] {i₀ i₁ : U} (hne : i₀ ≠ i₁)
    (G : (U → K) → ProbComp γ) :
    𝒟[$ᵗ (K × K) >>= fun ks => (prf.multiKey U).keygen >>= fun T =>
      G (Function.update (Function.update T i₀ ks.1) i₁ ks.2)] =
      𝒟[(prf.multiKey U).keygen >>= G] := by
  let : MeasurableSpace K := ⊤
  have hT := evalDist_multiKey_keygen_of_uniformKey prf U h
  have hK : 𝒟[$ᵗ K] = ProbabilityTheory.uniformOn Set.univ :=
    SampleableType.evalDist_uniformSample
  rw [SampleableType.uniformSample_prod_eq_bind]
  simp only [bind_assoc, pure_bind]
  calc _ = 𝒟[$ᵗ K >>= fun u₀ => (prf.multiKey U).keygen >>= fun T =>
        G (Function.update T i₀ u₀)] :=
        evalDist_bind_congr_of_support _ _ _ fun u₀ _ => by
          simp_rw [Function.update_comm hne]
          exact evalDist_bind_bind_update ($ᵗ K) _ hK hT i₁
            (fun g => G (Function.update g i₀ u₀))
    _ = _ := evalDist_bind_bind_update ($ᵗ K) _ hK hT i₀ G

end multiKey

/-! ## Forwarding lemmas for the PRF query implementations

How `prfRealQueryImpl`/`prfIdealQueryImpl` act on a computation lifted in from the ambient
`unifSpec` (their identity-handled left summand) and on a function (`Sum.inr`) query. These are the
facts a PRF distinguisher reduction needs when it forwards its own uniform sampling / oracle access
through the PRF experiment: the `unifSpec` side is transparent, and an `inr` query is exactly the
candidate function (real: `prf.eval k`; ideal: the lazy random oracle). -/

/-- The real PRF handler is transparent on a computation lifted in from `unifSpec`: its
`unifSpec` side is the identity handler and the function oracle is never consulted. -/
lemma simulateQ_prfRealQueryImpl_liftComp (prf : PRFScheme K D R) (k : K)
    {β : Type} (ob : OracleComp unifSpec β) :
    simulateQ (prf.prfRealQueryImpl k) (OracleComp.liftComp ob (PRFOracleSpec D R)) = ob := by
  simp [prfRealQueryImpl, QueryImpl.simulateQ_add_liftM_left]

/-- The ideal (lazy random oracle) PRF handler is transparent on a computation lifted in from
`unifSpec`, threading the cache: the result is just `ob` lifted into the cache state monad. -/
lemma simulateQ_prfIdealQueryImpl_liftComp [DecidableEq D] [SampleableType R]
    {β : Type} (ob : OracleComp unifSpec β) :
    simulateQ (prfIdealQueryImpl (D := D) (R := R)) (OracleComp.liftComp ob (PRFOracleSpec D R))
      = (liftM ob : StateT ((D →ₒ R).QueryCache) ProbComp β) := by
  rw [prfIdealQueryImpl, OracleSpec.romImpl_eq_passthrough_add]
  simp [QueryImpl.simulateQ_add_liftM_left]

/-- A function query (`Sum.inr`) under the real PRF handler evaluates the PRF. -/
lemma simulateQ_prfRealQueryImpl_inr (prf : PRFScheme K D R) (k : K) (d : D) :
    simulateQ (prf.prfRealQueryImpl k)
        (liftM (OracleSpec.query (Sum.inr d) : OracleQuery (PRFOracleSpec D R) R))
      = pure (prf.eval k d) := by
  rw [simulateQ_spec_query, prfRealQueryImpl_apply_inr]

/-- A function query (`Sum.inr`) under the ideal PRF handler is the lazy random oracle at that
point. -/
lemma simulateQ_prfIdealQueryImpl_inr [DecidableEq D] [SampleableType R] (q : D) :
    simulateQ (prfIdealQueryImpl (D := D) (R := R))
        (liftM (OracleSpec.query (Sum.inr q) : OracleQuery (PRFOracleSpec D R) R))
      = (D →ₒ R).randomOracle q := by
  rw [simulateQ_spec_query, prfIdealQueryImpl_apply_inr]

@[simp] lemma simulateQ_prfRealQueryImpl_functionQuery
    (prf : PRFScheme K D R) (k : K) (d : D) :
    simulateQ (prf.prfRealQueryImpl k) (functionQuery d) = pure (prf.eval k d) :=
  simulateQ_prfRealQueryImpl_inr prf k d

@[simp] lemma simulateQ_prfIdealQueryImpl_functionQuery
    [DecidableEq D] [SampleableType R] (d : D) :
    simulateQ (prfIdealQueryImpl (D := D) (R := R)) (functionQuery d) =
      (D →ₒ R).randomOracle d :=
  simulateQ_prfIdealQueryImpl_inr d

end PRFScheme
