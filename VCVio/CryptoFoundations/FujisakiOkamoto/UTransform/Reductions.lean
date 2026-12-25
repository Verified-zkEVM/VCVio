/-
Copyright (c) 2026 Skas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skas
-/

module

public import VCVio.CryptoFoundations.FujisakiOkamoto.TTransformBound
public import VCVio.CryptoFoundations.FujisakiOkamoto.UTransform
public import VCVio.CryptoFoundations.PRF.HiddenBit
public import VCVio.CryptoFoundations.FujisakiOkamoto.UTransform.Games

/-!
# Reductions and games for the implicit-rejection U-transform

This file defines the objects of the random-oracle IND-CCA bound for
`UTransform pke (fun m _ => m) (implicitRejection prf)`. That is the transform `U^⊥̸_m` of HHK17,
Section 3.2.3, with implicit rejection and the key derived from the message alone. The objects
are the phase-split query budgets of an IND-CCA adversary, the named reductions `prfReduction`
and `owPcaReduction`, and the intermediate games G1 to G3 as Boolean biases.

* G1 `fallbackLazyBias`: the implicit-rejection fallback `prf.eval kPrf` is a lazy random function
  on ciphertexts.
* G2 `simulatedBias`: decapsulation is secret-key-free, answered by a lazy table `T` on
  ciphertexts, with the hash `H m` answered by `T (encrypt pk m (G m))`.
* G3 `freshKeyBias`: as G2, with the real challenge key replaced by a fresh uniform key.

The hops between the games and the main bound are in `UTransform/Security.lean`.
-/

public section

open OracleComp OracleSpec ENNReal
open KEMScheme PRFScheme

namespace FujisakiOkamoto.UTransformSecurity

variable {M PK SK R C KPRF K : Type}
  [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K]
  {pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C} {prf : PRFScheme KPRF C K}

/-! ## Query budgets -/

/-- Phase-split query budgets for an IND-CCA adversary against `uKEM pke prf`. Before the
challenge the adversary makes at most `qH₁` hash queries and `qD₁` decapsulation queries; after
the challenge it makes at most `qH₂` and `qD₂`. Hash queries are the index `.inl (.inr _)` of
`IND_CCA_oracleSpec`, and decapsulation queries are the index `.inr _`. -/
@[expose]
def IND_CCA_MakesAtMostQueries (adv : IND_CCA_Adversary (uKEM pke prf))
    (qH₁ qD₁ qH₂ qD₂ : ℕ) : Prop :=
  (∀ pk, (adv.preChallenge pk).IsQueryBoundP (· matches .inl (.inr _)) qH₁ ∧
    (adv.preChallenge pk).IsQueryBoundP (· matches .inr _) qD₁) ∧
  (∀ st cStar k, (adv.postChallenge st cStar k).IsQueryBoundP (· matches .inl (.inr _)) qH₂ ∧
    (adv.postChallenge st cStar k).IsQueryBoundP (· matches .inr _) qD₂)

/-! ## OW-PCVA reduction machinery -/

/-- Oracle spec of the OW-PCVA game for `TTransform pke`, which the reduction runs against. -/
abbrev OwSpec (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C) :=
  OW_PCVA_oracleSpec (TTransform (m := OracleComp (TTransform.oracleSpec M R)) pke)

/-- State of the OW-PCVA reduction: the lazy table `T` on ciphertexts, and the messages
hash-queried so far, in order. -/
abbrev OwState (M C K : Type) := (C →ₒ K).QueryCache × List M

/-- Runs a lazily sampled table action inside the logged state. Its uniform samples come from
`ProbComp`, lifted into the OW-PCVA oracle monad. -/
@[expose]
noncomputable def lazyLog (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C)
    (x : StateT (C →ₒ K).QueryCache ProbComp K) :
    StateT (OwState M C K) (OracleComp (OwSpec pke)) K :=
  fun s => (fun r => (r.1, (r.2, s.2))) <$>
    (liftM (x.run s.1) : OracleComp (OwSpec pke) (K × (C →ₒ K).QueryCache))

/-- Records the message of a hash query in the logged state. -/
@[expose]
def logMsg (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C) (msg : M) :
    StateT (OwState M C K) (OracleComp (OwSpec pke)) Unit :=
  modify fun s => (s.1, s.2 ++ [msg])

/-- The coin oracle `G msg` of the T transform, a single query to `TTransform.oracleSpec`. -/
@[expose]
noncomputable def coinQuery (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C) (msg : M) :
    OracleComp (OwSpec pke) R :=
  liftM ((TTransform.oracleSpec M R).query (.inr msg))

/-! ## Named reductions -/

/-- PRF reduction. It runs the IND-CCA game against `uKEM pke prf` with the implicit-rejection
fallback `prf.eval kPrf c` replaced by a query to the PRF oracle at `c`. It draws the coin table
`g : M → R` and the key table `h : M → K` in full before it runs the adversary, so it is an
efficient program only when `M` is small. It draws a hidden bit `β` and outputs whether the
game's guess equals `β`. Its PRF advantage is therefore the advantage of the game, with a factor
of two removed by the `boolBias` normalization of `hop_prf`. -/
@[expose]
noncomputable def prfReduction [Fintype M] (adv : IND_CCA_Adversary (uKEM pke prf)) :
    OracleComp (PRFOracleSpec C K) Bool := do
  let g ← liftM ($ᵗ (M → R) : ProbComp (M → R))
  let h ← liftM ($ᵗ (M → K) : ProbComp (M → K))
  let (pk, sk) ← liftM (pke.keygen : ProbComp (PK × SK))
  ccaExp (m := OracleComp (PRFOracleSpec C K)) pk (fun msg => pure (g msg))
    (fun msg => pure (h msg))
    (decapsOf pke g pk sk (fun msg => pure (h msg)) fun c => functionQuery c)
    (encChal pke pk g fun msg _ => pure (h msg)) adv

/-- OW-PCVA reduction. The OW-PCVA game gives `(pk, c*)`, where `c* = encrypt pk m* (G m*)` for a
hidden uniform `m*`. The reduction replays both phases of the IND-CCA adversary without the secret
key. Decapsulation is answered by the lazy table `T` on ciphertexts, and a hash query on `m` is
answered by `T(encrypt pk m (G m))`, using one coin query `G m`. The reduction records every
hash-queried message. After the game it runs the plaintext-checking oracle on the recorded messages
against `c*`, and outputs the first accepted one, or a uniform message if none is accepted.

Accounting. A hash query at `m*`, in either phase, reveals the challenge key `T(c*)`. Pre-challenge
queries are recorded like post-challenge ones, since `c*` is given to the reduction at the start.
If `m*` decrypts correctly, every message accepted against `c*` equals `m*`, so the reduction
outputs `m*` whenever `m*` was recorded. Thus all `qH₁ + qH₂` hash queries of both phases are paid
by `OW_PCVA_Advantage`, which is why the plaintext-checking budget is `qH₁ + qH₂`. No separate
`qH₁ / |M|` term is needed. If `m*` decrypts incorrectly, its failure is paid by the single `δ`
term of `prEvent_jointRun_touched_le`. -/
@[expose]
noncomputable def owPcaReduction (adv : IND_CCA_Adversary (uKEM pke prf)) :
    OW_PCVA_Adversary (TTransform (m := OracleComp (TTransform.oracleSpec M R)) pke) :=
  fun pk cStar => do
    let coin : M → StateT (OwState M C K) (OracleComp (OwSpec pke)) R := fun msg => do
      logMsg pke msg
      liftM (coinQuery pke msg)
    let hk : M → StateT (OwState M C K) (OracleComp (OwSpec pke)) K := fun msg => do
      logMsg pke msg
      let r ← liftM (coinQuery pke msg)
      lazyLog pke ((C →ₒ K).randomOracle (pke.encrypt pk msg r))
    let dec : C → StateT (OwState M C K) (OracleComp (OwSpec pke)) (Option K) := fun c =>
      some <$> lazyLog pke ((C →ₒ K).randomOracle c)
    let chal : StateT (OwState M C K) (OracleComp (OwSpec pke)) (C × K) := do
      let k ← lazyLog pke ((C →ₒ K).randomOracle cStar)
      return (cStar, k)
    let (_, s) ← (ccaExp (m := StateT (OwState M C K) (OracleComp (OwSpec pke))) pk coin hk dec
      chal adv).run ((∅ : (C →ₒ K).QueryCache), ([] : List M))
    let accepted ← s.2.findM? fun msg => (OwSpec pke).query (.inr (.inl (cStar, msg)))
    match accepted with
    | some msg => return msg
    | none => liftM ($ᵗ M : ProbComp M)

/-! ## Intermediate games

Each intermediate game is the bias `boolBias` of the same IND-CCA experiment with one change. -/

/-- Game G1: the implicit-rejection fallback is a lazy random function on ciphertexts instead of
`prf.eval kPrf`. -/
@[expose]
noncomputable def fallbackLazyBias [Fintype M] (adv : IND_CCA_Adversary (uKEM pke prf)) :
    ℝ≥0∞ :=
  (𝒟[do
    let g ← $ᵗ (M → R)
    let h ← $ᵗ (M → K)
    let (pk, sk) ← pke.keygen
    (ccaExp (m := StateT (C →ₒ K).QueryCache ProbComp) pk (fun msg => pure (g msg))
      (fun msg => pure (h msg))
      (decapsOf pke g pk sk (fun msg => pure (h msg)) fun c => (C →ₒ K).randomOracle c)
      (encChal pke pk g fun msg _ => pure (h msg)) adv).run' ∅]).boolBias

/-- Game G2: decapsulation is secret-key-free. A ciphertext `c` is answered by the table entry
`T(c)`, a hash query on `m` is answered by `T(encrypt pk m (G m))`, and the challenge ciphertext is
`c* = encrypt pk m* (G m*)` with challenge key `T(c*)`. -/
@[expose]
noncomputable def simulatedBias [Fintype M] (adv : IND_CCA_Adversary (uKEM pke prf)) : ℝ≥0∞ :=
  (𝒟[do
    let g ← $ᵗ (M → R)
    let (pk, _) ← pke.keygen
    (ccaExp (m := StateT (C →ₒ K).QueryCache ProbComp) pk (fun msg => pure (g msg))
      (fun msg => (C →ₒ K).randomOracle (pke.encrypt pk msg (g msg)))
      (fun c => some <$> (C →ₒ K).randomOracle c)
      (encChal pke pk g fun _ c => (C →ₒ K).randomOracle c) adv).run' ∅]).boolBias

/-- Game G3: as G2, but the real challenge key `T(c*)` is replaced by a fresh uniform key. -/
@[expose]
noncomputable def freshKeyBias [Fintype M] (adv : IND_CCA_Adversary (uKEM pke prf)) : ℝ≥0∞ :=
  (𝒟[do
    let g ← $ᵗ (M → R)
    let (pk, _) ← pke.keygen
    (ccaExp (m := StateT (C →ₒ K).QueryCache ProbComp) pk (fun msg => pure (g msg))
      (fun msg => (C →ₒ K).randomOracle (pke.encrypt pk msg (g msg)))
      (fun c => some <$> (C →ₒ K).randomOracle c)
      (encChal pke pk g fun _ _ => liftM ($ᵗ K : ProbComp K)) adv).run' ∅]).boolBias

end FujisakiOkamoto.UTransformSecurity

end
