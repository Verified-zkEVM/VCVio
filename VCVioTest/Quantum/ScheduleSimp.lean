/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.Quantum.Comp.HistorySchedule
public import VCVio.Quantum.Foundations.FinCompletion

/-!
# Simplification of query schedules and finite outcomes

A single call to `simp` must expose each constructor of the rank bound.
It must also recover an original outcome after the completion shifts its index.

These tests fail if a rank constructor or the shifted outcome stops simplifying in one call.
-/

public section

open Quantum QuantumComp

variable {spec : QuantumOracleSpec} {L : LocalSig} {Z : QReg → Type*}
  {A : QReg} (select : spec.Port → Bool) (width : spec.Port → ℕ)

example (a : Z A) (n k : ℕ) :
    RankBound select width (QuantumComp.pure a : QuantumComp L spec Z A) n k := by simp

example (o : L.Op A)
    (next : (b : L.Outcome o) → QuantumComp L spec Z (L.next o b)) (n k : ℕ) :
    RankBound select width (primBind o next) n k ↔
      ∀ b, RankBound select width (next b) n k := by simp

example (i : spec.Port) (E : QReg) (e : A ≃ spec.In i × E)
    (next : spec.Result i → QuantumComp L spec Z (QReg.of (spec.Out i × E))) (n k : ℕ) :
    RankBound select width (queryBind i E e next) n k ↔
      if select i && n == 0 then width i ≤ k
      else ∀ r, RankBound select width (next r) (n - (select i).toNat) k := by simp

variable {n : ℕ}

example (op : SubInstrument A A (Fin n)) (ρ : SubState A) (i : Fin n) :
    op.completeFin.post ρ i.succ = op.post ρ i := by simp
