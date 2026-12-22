/-
Copyright (c) 2026 Skas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skas
-/

module

public import VCVio.CryptoFoundations.FujisakiOkamoto.UTransform.Reductions
public import VCVio.CryptoFoundations.FujisakiOkamoto.UTransform.SimDefs
public import VCVio.OracleComp.QueryTracking.RandomOracle.StatefulTable

/-!
# Lazy-cache IND-CCA games for the implicit-rejection U-transform

The games `lazyG2Bias` and `lazyG3Bias` restate the simulated and fresh-key games with lazy caches.
The until-bad couplings need the tables to be sampled on first read.

* `LazyCaches`: the cache of the coin oracle `M →ₒ R`, the cache of the key oracle `M →ₒ K`, and
  the cache of the ciphertext oracle `C →ₒ K`.
* `lazyImpl`: the hash oracles answered lazily from these caches, as one stateful handler.
* `lazyG2Bias`, `lazyG3Bias`: the two games in the lazy caches.

## Main definitions

* `FujisakiOkamoto.UTransformSecurity.LazyCaches`, `lazyImpl`.
* `FujisakiOkamoto.UTransformSecurity.encChalM`: the challenge with a monadic coin oracle.
* `FujisakiOkamoto.UTransformSecurity.lazyG2Bias`, `lazyG3Bias`.
-/

public section

open OracleComp OracleSpec ENNReal MeasureTheory
open KEMScheme PRFScheme

namespace FujisakiOkamoto.UTransformSecurity

variable {M PK SK R C KPRF K : Type}
  [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K]
  {pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C} {prf : PRFScheme KPRF C K}

/-- The lazy caches of the coin oracle `M →ₒ R`, the key oracle `M →ₒ K`, and the ciphertext
oracle `C →ₒ K`. -/
abbrev LazyCaches (M R K C : Type) [DecidableEq M] [DecidableEq C] :=
  (M →ₒ R).QueryCache × ((M →ₒ K).QueryCache × (C →ₒ K).QueryCache)

/-- The lazy hash oracles: coin queries, key queries and ciphertext queries, each answered by a
lazy random oracle with its own cache inside `LazyCaches`. -/
@[expose]
noncomputable def lazyImpl :
    QueryImpl ((M →ₒ R) + ((M →ₒ K) + (C →ₒ K))) (StateT (LazyCaches M R K C) ProbComp) :=
  QueryImpl.parallelStateT (M →ₒ R).randomOracle
    (QueryImpl.parallelStateT (M →ₒ K).randomOracle (C →ₒ K).randomOracle)

/-- The lazy coin table `g` at `msg`. -/
@[expose]
noncomputable def lazyCoin (msg : M) : StateT (LazyCaches M R K C) ProbComp R :=
  lazyImpl (Sum.inl msg)

/-- The lazy ciphertext table `T` at `c`. -/
@[expose]
noncomputable def lazyCt (c : C) : StateT (LazyCaches M R K C) ProbComp K :=
  lazyImpl (Sum.inr (Sum.inr c))

/-- Challenge pair with a monadic coin oracle `coin`. This is `encChal` with `pure ∘ g` as the
coin oracle, after `pure_bind`. -/
@[expose]
noncomputable def encChalM {m : Type → Type} [Monad m] [MonadLiftT ProbComp m]
    (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C) (pk : PK) (coin : M → m R)
    (chalKey : M → C → m K) : m (C × K) := do
  let msg ← ($ᵗ M : ProbComp M)
  let r ← coin msg
  let c := pke.encrypt pk msg r
  let k ← chalKey msg c
  return (c, k)

/-- Lazy G2: the simulatedBias game with the coin table `g` lazy. The key oracle answers
`T (encrypt pk msg (g msg))` and decapsulation answers `T c`, both through the lazy ciphertext
cache. -/
@[expose]
noncomputable def lazyG2Bias [Fintype M] (adv : IND_CCA_Adversary (uKEM pke prf)) : ℝ≥0∞ :=
  (𝒟[do
    let (pk, _) ← pke.keygen
    (ccaExp (m := StateT (LazyCaches M R K C) ProbComp) pk lazyCoin
      (fun msg => do
        let r ← lazyCoin msg
        lazyCt (pke.encrypt pk msg r))
      (fun c => some <$> lazyCt c)
      (encChalM pke pk lazyCoin fun _ c => lazyCt c) adv).run' (∅, ∅, ∅)]).boolBias

/-- Lazy G3: the freshKeyBias game, which is lazy G2 with a uniform challenge key. -/
@[expose]
noncomputable def lazyG3Bias [Fintype M] (adv : IND_CCA_Adversary (uKEM pke prf)) : ℝ≥0∞ :=
  (𝒟[do
    let (pk, _) ← pke.keygen
    (ccaExp (m := StateT (LazyCaches M R K C) ProbComp) pk lazyCoin
      (fun msg => do
        let r ← lazyCoin msg
        lazyCt (pke.encrypt pk msg r))
      (fun c => some <$> lazyCt c)
      (encChalM pke pk lazyCoin fun _ _ => liftM ($ᵗ K : ProbComp K)) adv).run' (∅, ∅, ∅)]).boolBias

/-- Frozen G3 as a Boolean-valued computation: the body of `freshKeyBias`. -/
@[expose]
noncomputable def freshKeyRun [Fintype M] (adv : IND_CCA_Adversary (uKEM pke prf)) :
    ProbComp Bool := do
  let g ← $ᵗ (M → R)
  let (pk, _) ← pke.keygen
  (ccaExp (m := StateT (C →ₒ K).QueryCache ProbComp) pk (fun msg => pure (g msg))
    (fun msg => (C →ₒ K).randomOracle (pke.encrypt pk msg (g msg)))
    (fun c => some <$> (C →ₒ K).randomOracle c)
    (encChal pke pk g fun _ _ => liftM ($ᵗ K : ProbComp K)) adv).run' ∅

end FujisakiOkamoto.UTransformSecurity
