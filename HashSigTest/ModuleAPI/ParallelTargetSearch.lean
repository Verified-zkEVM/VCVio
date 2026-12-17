/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.TargetSearch

/-!
# Parallel SHAKE-128s structural target certificates

These examples check two structural target bounds on the canonical overlay.
Charging every evaluation as a separate round would invalidate both budgets.
-/

public section
open Quantum SLHDSA.SHAKE128s
open scoped ENNReal
open CanonicalOverlay CanonicalOverlay.Parallel

variable {X : Type} [Fintype X] [DecidableEq X]
  {L : LocalSig} {Z : QReg → Type} {A : QReg}
  (I : L.Interp) (address : X → Bytes)
  (x : PublicKey → QuantumComp L (Parallel.spec X) Z A)
  (initial : SubState (A × Unit)) (forge : (Σ B, Z B) → Game.Forgery)
  (D : Finset Bytes) (domain : canonicalDomain ⊆ D)

include domain in
example (depth : ∀ pk, (x pk).IsQueryChargeBound (fun i => (direct X i).toNat) (2 ^ 24))
    (work : ∀ pk, (x pk).IsQueryChargeBound (width X) (2 ^ 72)) :
    targetMass I address x initial forge D < 1 / 2 ^ 29 := by
  refine lt_of_le_of_lt (targetMass_le_of_work_depth I address x initial forge D domain
    depth work (b := 2 ^ 48) (by norm_num)) ?_
  apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_pow, ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num

include domain in
example (depth : ∀ pk, (x pk).IsQueryChargeBound (fun i => (direct X i).toNat) (2 ^ 40))
    (work : ∀ pk, (x pk).IsQueryChargeBound (width X) (2 ^ 80)) :
    targetMass I address x initial forge D < 15626 / 1000000 := by
  refine lt_of_le_of_lt (targetMass_le_of_work_depth I address x initial forge D domain
    depth work (b := 2 ^ 60) (by norm_num)) ?_
  apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_pow, ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num
