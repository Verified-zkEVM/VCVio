/-
Copyright (c) 2026 Skas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skas
-/

module

public import VCVio.CryptoFoundations.FujisakiOkamoto.UTransform.Reductions

/-!
# Touch-tracked runs for the simulation hop

This file defines the runs used to compare games G1 (`fallbackLazyBias`) and G2
(`simulatedBias`) of the implicit-rejection U-transform: the two games as Boolean-valued
computations, and G1 with the messages touched by the adversary recorded in its state. The coin
table `g` is shared and eager, and the key table `h` of G1 and the ciphertext table of both games
are lazy.

A message is touched when the adversary hashes it, when a decapsulation query decrypts to it, or
when it is the challenge message. A touched message is bad when its coins `g x` make the
decryption of its encryption fail.
-/

public section

open OracleComp OracleSpec ENNReal MeasureTheory
open KEMScheme PRFScheme

namespace FujisakiOkamoto.UTransformSecurity

variable {M PK SK R C KPRF K : Type}
  [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K]
  {pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C} {prf : PRFScheme KPRF C K}

/-- Touch-tracking state: the lazy `C → K` cache together with the messages touched so far. -/
abbrev TouchState (M C K : Type) [DecidableEq C] := (C →ₒ K).QueryCache × List M

/-- Lifts a computation on the lazy `C → K` cache to the touch-tracking state. -/
@[expose]
def liftCache {α : Type}
    (x : StateT (C →ₒ K).QueryCache ProbComp α) : StateT (TouchState M C K) ProbComp α :=
  fun s => do
    let (a, q) ← x s.1
    pure (a, (q, s.2))

/-- Records that the message `msg` has been touched. -/
@[expose]
def touchMsg (msg : M) : StateT (TouchState M C K) ProbComp Unit :=
  fun s => pure ((), (s.1, msg :: s.2))

/-- Decrypts `c` under `sk` and records the recovered message, if any, as touched. -/
@[expose]
def touchDec (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C)
    (sk : SK) (c : C) : StateT (TouchState M C K) ProbComp Unit :=
  match pke.decrypt sk c with
  | some msg => touchMsg msg
  | none => pure ()

/-- A touched message is bad when the coins `g x` fail to decrypt it under the current keys. -/
@[expose]
def touchedBad (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C) (pk : PK) (sk : SK)
    (g : M → R) (log : List M) : Bool :=
  log.any fun x => decide (pke.decrypt sk (pke.encrypt pk x (g x)) ≠ some x)

/-- Game G1 (`fallbackLazyBias`) with the touched messages recorded in the state. -/
@[expose]
noncomputable def loggedFallbackRun [Fintype M] (adv : IND_CCA_Adversary (uKEM pke prf)) :
    ProbComp (Bool × Bool) := do
  let g ← $ᵗ (M → R)
  let h ← $ᵗ (M → K)
  let (pk, sk) ← pke.keygen
  let (b, s) ← (ccaExp (m := StateT (TouchState M C K) ProbComp) pk
      (fun msg => touchMsg msg *> pure (g msg))
      (fun msg => touchMsg msg *> pure (h msg))
      (fun c => touchDec pke sk c *>
        decapsOf pke g pk sk (fun msg => pure (h msg))
          (fun c' => liftCache ((C →ₒ K).randomOracle c')) c)
      (encChal pke pk g fun msg _ => touchMsg msg *> pure (h msg)) adv).run (∅, [])
  pure (b, touchedBad pke pk sk g s.2)

/-- Game G1 (`fallbackLazyBias`) as a Boolean-valued computation. -/
@[expose]
noncomputable def fallbackRun [Fintype M] (adv : IND_CCA_Adversary (uKEM pke prf)) :
    ProbComp Bool := do
  let g ← $ᵗ (M → R)
  let h ← $ᵗ (M → K)
  let (pk, sk) ← pke.keygen
  (ccaExp (m := StateT (C →ₒ K).QueryCache ProbComp) pk (fun msg => pure (g msg))
      (fun msg => pure (h msg))
      (decapsOf pke g pk sk (fun msg => pure (h msg)) fun c => (C →ₒ K).randomOracle c)
      (encChal pke pk g fun msg _ => pure (h msg)) adv).run' ∅

/-- Game G2 (`simulatedBias`) as a Boolean-valued computation. -/
@[expose]
noncomputable def simulatedRun [Fintype M] (adv : IND_CCA_Adversary (uKEM pke prf)) :
    ProbComp Bool := do
  let g ← $ᵗ (M → R)
  let (pk, _) ← pke.keygen
  (ccaExp (m := StateT (C →ₒ K).QueryCache ProbComp) pk (fun msg => pure (g msg))
      (fun msg => (C →ₒ K).randomOracle (pke.encrypt pk msg (g msg)))
      (fun c => some <$> (C →ₒ K).randomOracle c)
      (encChal pke pk g fun _ c => (C →ₒ K).randomOracle c) adv).run' ∅

end FujisakiOkamoto.UTransformSecurity

end
