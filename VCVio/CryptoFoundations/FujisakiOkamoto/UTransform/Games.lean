/-
Copyright (c) 2026 Skas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skas
-/

module

public import VCVio.CryptoFoundations.FujisakiOkamoto.UTransform
public import VCVio.OracleComp.QueryTracking.RandomOracle.DependentTable

/-!
# Table-level IND-CCA games for the implicit-rejection U-transform

The public hash world of `uKEM pke prf` has two oracles, the coin oracle `M →ₒ R` and the key
oracle `M →ₒ K` (derivation input `kdInput m c = m`). This file answers both from eager tables:
`tableImpl g h` serves the coin table `g` and the key table `h`, with uniform queries forwarded.

`realTableGame adv g h` runs the IND-CCA game of `uKEM pke prf` against the fixed tables `g` and
`h`. `realTableBias adv` is the bias of that game with `g` and `h` sampled uniformly. The
conversion `IND_CCA_Advantage_eq_realTableBias` states that this bias equals the lazy-oracle
advantage `IND_CCA_Advantage UTransform.runtime adv`.

## Main definitions

* `FujisakiOkamoto.UTransformSecurity.uSpec`, `uKEM`: the oracle world and the KEM of the bound.
* `FujisakiOkamoto.UTransformSecurity.tableImpl`: the hash oracles answered by fixed tables.
* `FujisakiOkamoto.UTransformSecurity.realTableGame`: the IND-CCA game against fixed tables.
* `FujisakiOkamoto.UTransformSecurity.realTableBias`: the bias with uniform tables.

## Main statements

* `FujisakiOkamoto.UTransformSecurity.IND_CCA_Advantage_eq_realTableBias`: the lazy-to-table
  conversion.
-/

public section

open OracleComp OracleSpec ENNReal MeasureTheory
open KEMScheme PRFScheme

namespace FujisakiOkamoto.UTransformSecurity

/-- The public hash-oracle world of the implicit-rejection U-transform: derivation input
`kdInput m c = m`, so the key oracle is indexed by messages. -/
abbrev uSpec (M R K : Type) := UTransform.oracleSpec M R M K

/-- The U-transform KEM with implicit rejection keyed by the PRF `prf`, for the derivation input
`kdInput m c = m`. This is the object of the bound. -/
@[expose]
noncomputable def uKEM {M PK SK R C KPRF K : Type}
    [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K]
    (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C)
    (prf : PRFScheme KPRF C K) :
    KEMScheme (OracleComp (uSpec M R K)) K PK ((PK × SK) × KPRF) C :=
  UTransform (m := OracleComp (uSpec M R K)) pke (fun m _ => m) (implicitRejection prf)

variable {M PK SK R C KPRF K : Type}
  [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K]
  {pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C} {prf : PRFScheme KPRF C K}

/-- The hash oracles of `uSpec M R K` answered from the eager coin table `g : M → R` and key table
`h : M → K`, with uniform queries forwarded to `ProbComp`. -/
@[expose]
noncomputable def tableImpl (g : M → R) (h : M → K) : QueryImpl (uSpec M R K) ProbComp :=
  unifFwdAnswerImpl (QueryImpl.add (QueryImpl.ofFn (spec := M →ₒ R) g)
    (QueryImpl.ofFn (spec := M →ₒ K) h))

/-- The IND-CCA game of `uKEM pke prf` against the fixed hash tables `g` and `h`. The game is
run to completion by `tableImpl g h`, so the result is a `ProbComp Bool`. -/
@[expose]
noncomputable def realTableGame (adv : IND_CCA_Adversary (uKEM pke prf)) (g : M → R) (h : M → K) :
    ProbComp Bool :=
  simulateQ (tableImpl g h) (IND_CCA_Game (kem := uKEM pke prf) UTransform.runtime adv)

/-- The bias of the table-level IND-CCA game with uniform coin and key tables. -/
@[expose]
noncomputable def realTableBias [Fintype M] (adv : IND_CCA_Adversary (uKEM pke prf)) : ℝ≥0∞ :=
  (𝒟[do let g ← $ᵗ (M → R); let h ← $ᵗ (M → K); realTableGame adv g h]).boolBias

/-! ## Parametric IND-CCA experiment

Every intermediate game is one experiment `ccaExp`, run in an arbitrary monad `m` that can
sample `ProbComp`. The games differ only in the handlers: the coin oracle `coin`, the key oracle
`hk`, decapsulation `dec`, and the challenge pair `chal`.
-/

/-- Handler for the oracles of `IND_CCA_oracleSpec (uKEM pke prf)` in a monad `m`. Uniform queries
are sampled, coin and key queries are answered by `coin` and `hk`, and decapsulation by `dec`. -/
@[expose]
noncomputable def ccaHandler {m : Type → Type} [Monad m] [MonadLiftT ProbComp m]
    (coin : M → m R) (hk : M → m K) (dec : C → m (Option K)) :
    QueryImpl (IND_CCA_oracleSpec (uKEM pke prf)) m :=
  let unifH : QueryImpl unifSpec m :=
    ⟨fun n => (liftM (unifSpec.query n) : ProbComp (unifSpec.Range n))⟩
  let coinH : QueryImpl (M →ₒ R) m := ⟨coin⟩
  let keyH : QueryImpl (M →ₒ K) m := ⟨hk⟩
  let decH : QueryImpl (C →ₒ Option K) m := ⟨dec⟩
  QueryImpl.add (QueryImpl.add unifH (QueryImpl.add coinH keyH)) decH

/-- The challenge pair of the IND-CCA game. A uniform message `msg` is encrypted under the coins
`g msg`, and the challenge key is `chalKey msg c` for the ciphertext `c`. -/
@[expose]
noncomputable def encChal {m : Type → Type} [Monad m] [MonadLiftT ProbComp m]
    (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C) (pk : PK) (g : M → R)
    (chalKey : M → C → m K) : m (C × K) := do
  let msg ← ($ᵗ M : ProbComp M)
  let c := pke.encrypt pk msg (g msg)
  let k ← chalKey msg c
  return (c, k)

/-- Decapsulation of the implicit-rejection U-transform with coin table `g`, key handler `hk` and
rejection fallback `fb`. A ciphertext that decrypts to `msg` and re-encrypts to itself is answered
by `hk msg`, and any other ciphertext by `fb c`. -/
@[expose]
noncomputable def decapsOf {m : Type → Type} [Monad m]
    (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C) (g : M → R) (pk : PK) (sk : SK)
    (hk : M → m K) (fb : C → m K) (c : C) : m (Option K) :=
  match pke.decrypt sk c with
  | none => some <$> fb c
  | some msg => if pke.encrypt pk msg (g msg) = c then some <$> hk msg else some <$> fb c

/-- The IND-CCA experiment with public key `pk`, coin handler `coin`, key handler `hk`,
decapsulation `dec`, and challenge pair `chal`. The post-challenge phase refuses the challenge
ciphertext. -/
@[expose]
noncomputable def ccaExp {m : Type → Type} [Monad m] [MonadLiftT ProbComp m]
    (pk : PK) (coin : M → m R) (hk : M → m K) (dec : C → m (Option K)) (chal : m (C × K))
    (adv : IND_CCA_Adversary (uKEM pke prf)) : m Bool := do
  let st ← simulateQ (ccaHandler coin hk dec) (adv.preChallenge pk)
  let b ← ($ᵗ Bool : ProbComp Bool)
  let (cStar, kReal) ← chal
  let kRand ← ($ᵗ K : ProbComp K)
  let b' ← simulateQ (ccaHandler coin hk fun c => if c = cStar then pure none else dec c)
    (adv.postChallenge st cStar (if b then kReal else kRand))
  return (b == b')

/-! ## Lazy-to-table conversion

The lazy hash oracles of `UTransform.queryImpl` keep two caches, one for the coin oracle and one
for the key oracle. They are first identified with the parallel state handler of the two
random oracles, then merged into one cache on the sum domain `M ⊕ M`, which is a complete table
sampled uniformly. The eager tables `tableImpl g h` are the uniform law of that complete table. -/

/-- A pair of total tables is a total table on the sum domain `M ⊕ M`. -/
@[expose]
noncomputable def tableEquiv :
    ((M → R) × (M → K)) ≃ ((t : M ⊕ M) → ((M →ₒ R) + (M →ₒ K)).Range t) where
  toFun p t := match t with
    | Sum.inl m => p.1 m
    | Sum.inr m => p.2 m
  invFun g := (fun m => g (Sum.inl m), fun m => g (Sum.inr m))
  left_inv p := rfl
  right_inv g := by
    funext t
    cases t <;> rfl

omit [DecidableEq M] [SampleableType M] [SampleableType R] [SampleableType K] in
lemma tableEquiv_ofFn (g : M → R) (h : M → K) :
    QueryImpl.ofFn (spec := (M →ₒ R) + (M →ₒ K)) (tableEquiv (g, h)) =
      QueryImpl.add (QueryImpl.ofFn (spec := M →ₒ R) g) (QueryImpl.ofFn (spec := M →ₒ K) h) := by
  ext t
  cases t <;> rfl

omit [SampleableType M] in
lemma evalDist_romImpl_run'_eq_table [Fintype M]
    (oa : OracleComp (unifSpec + ((M →ₒ R) + (M →ₒ K))) Bool) :
    𝒟[(simulateQ ((M →ₒ R) + (M →ₒ K)).romImpl oa).run' ∅] =
      𝒟[do let g ← $ᵗ (M → R); let h ← $ᵗ (M → K); simulateQ (tableImpl g h) oa] := by
  classical
  let _ : SampleableType ((t : M ⊕ M) → ((M →ₒ R) + (M →ₒ K)).Range t) :=
    SampleableType.ofEquiv tableEquiv
  have h := OracleComp.evalDist_simulateQ_romImpl_run'_eq_completeTable
    (spec := (M →ₒ R) + (M →ₒ K)) oa ∅
  simp only [completeTable_empty] at h
  rw [h]
  have hs : ($ᵗ ((t : M ⊕ M) → ((M →ₒ R) + (M →ₒ K)).Range t) :
      ProbComp ((t : M ⊕ M) → ((M →ₒ R) + (M →ₒ K)).Range t)) =
      tableEquiv <$> ($ᵗ ((M → R) × (M → K))) := rfl
  rw [hs, SampleableType.uniformSample_prod_eq_bind]
  simp [bind_assoc, tableImpl, tableEquiv_ofFn]

omit [SampleableType M] in
lemma coin_run_eq_parallel (t : M) (p : (M →ₒ R).QueryCache × (M →ₒ K).QueryCache) :
    (UTransform.coinOracleImpl (M := M) (R := R) (KD := M) (K := K) t).run p =
      (QueryImpl.parallelStateT (M →ₒ R).randomOracle (M →ₒ K).randomOracle (Sum.inl t)).run p := by
  obtain ⟨c1, c2⟩ := p
  rcases hc : c1 t with _ | u
  · simp [UTransform.coinOracleImpl, QueryImpl.parallelStateT, hc]
  · simp [UTransform.coinOracleImpl, QueryImpl.parallelStateT, hc]

omit [SampleableType M] in
lemma key_run_eq_parallel (t : M) (p : (M →ₒ R).QueryCache × (M →ₒ K).QueryCache) :
    (UTransform.keyOracleImpl (M := M) (R := R) (KD := M) (K := K) t).run p =
      (QueryImpl.parallelStateT (M →ₒ R).randomOracle (M →ₒ K).randomOracle (Sum.inr t)).run p := by
  obtain ⟨c1, c2⟩ := p
  rcases hc : c2 t with _ | u
  · simp [UTransform.keyOracleImpl, QueryImpl.parallelStateT, hc]
  · simp [UTransform.keyOracleImpl, QueryImpl.parallelStateT, hc]

omit [SampleableType M] in
lemma queryImpl_eq_parallel :
    (UTransform.queryImpl (M := M) (R := R) (KD := M) (K := K)) =
      QueryImpl.parallelStateT (M →ₒ R).randomOracle (M →ₒ K).randomOracle := by
  ext t p
  cases t with
  | inl m => exact coin_run_eq_parallel m p
  | inr m => exact key_run_eq_parallel m p

omit [SampleableType M] in
lemma evalDist_pair_run' (G : OracleComp (unifSpec + ((M →ₒ R) + (M →ₒ K))) Bool) :
    𝒟[(simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT ((M →ₒ R).QueryCache × (M →ₒ K).QueryCache) ProbComp) +
          UTransform.queryImpl (M := M) (R := R) (KD := M) (K := K)) G).run'
        ((∅ : (M →ₒ R).QueryCache), (∅ : (M →ₒ K).QueryCache))] =
      𝒟[(simulateQ ((M →ₒ R) + (M →ₒ K)).romImpl G).run' ∅] := by
  rw [queryImpl_eq_parallel]
  have hC := OracleComp.map_run_simulateQ_add_parallelStateT_randomOracle
    (QueryImpl.ofLift unifSpec ProbComp) G (∅, ∅)
  have hE : QueryCache.addEquiv (M →ₒ R) (M →ₒ K) (∅, ∅) = ∅ := by simp
  have h2 : (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT ((M →ₒ R).QueryCache × (M →ₒ K).QueryCache) ProbComp) +
          QueryImpl.parallelStateT (M →ₒ R).randomOracle (M →ₒ K).randomOracle) G).run' (∅, ∅) =
      (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (((M →ₒ R) + (M →ₒ K)).QueryCache) ProbComp) +
          ((M →ₒ R) + (M →ₒ K)).randomOracle) G).run'
        (QueryCache.addEquiv (M →ₒ R) (M →ₒ K) (∅, ∅)) := by
    simp only [StateT.run'_eq]
    have hF := congrArg (fun x => Prod.fst <$> x) hC
    simpa [Functor.map_map] using hF
  rw [h2, hE]
  rfl

/-- **Lazy-to-table conversion.** The IND-CCA advantage of `uKEM pke prf` under the lazy
`UTransform.runtime` equals the bias of the table-level game with uniform coin and key tables.

Proof. Unfold `IND_CCA_Advantage`, `realTableBias` and `UTransform.runtime`, and use
`ProbCompRuntime.withStateOracle_evalDist` to expose the pair of lazy caches started empty. The
lazy oracle `UTransform.queryImpl` is the parallel state handler of the two random oracles, and
the merged cache on `M ⊕ M` is the single random oracle of the sum spec (`evalDist_pair_run'`).
That single random oracle, run from an empty cache, has the law of a uniform total table on
`M ⊕ M` (`OracleComp.evalDist_simulateQ_romImpl_run'_eq_completeTable`), which is a uniform pair
of tables (`evalDist_romImpl_run'_eq_table`). -/
theorem IND_CCA_Advantage_eq_realTableBias [Fintype M] (adv : IND_CCA_Adversary (uKEM pke prf)) :
    IND_CCA_Advantage UTransform.runtime adv = realTableBias adv := by
  classical
  unfold IND_CCA_Advantage realTableBias UTransform.runtime
  rw [ProbCompRuntime.withStateOracle_evalDist, evalDist_pair_run', evalDist_romImpl_run'_eq_table]
  rfl

end FujisakiOkamoto.UTransformSecurity
