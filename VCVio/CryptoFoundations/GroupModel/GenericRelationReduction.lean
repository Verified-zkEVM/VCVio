/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/

module
public import VCVio.CryptoFoundations.GroupModel.GenericRelation
public import VCVio.CryptoFoundations.GroupModel.Virtualize
import VCVio.CryptoFoundations.GroupModel.Certificate

/-!
# Generic discrete-log relations through a certified reduction to DLog

The reduction `DiscreteLogRelation.reduction` from relation finding to discrete logarithm is
written here as a generic program, `DiscreteLogRelation.reductionProgram`. On the DLog table
`[g, Z]` it samples `x, y : ι → F` with private coins. Its setup
(`DiscreteLogRelation.reductionSetup`) allocates one zero entry with one scalar multiplication and
programs slot `i` as `x i • g + y i • Z` with two scalar multiplications and one addition
(`DiscreteLogRelation.reductionPoint`). The program runs the relation adversary through
`GroupModel.virtualize`, which keeps the adversary's handles private and translates its
out-of-range handles to the zero entry. It returns the quotient of `DiscreteLogRelation.reduction`.

The adversary is generic, the reduction is the standard one written as a generic program, and the
problem it reduces to is generic DLog, all in one group (`groupSig`).

## Main statements

* `DiscreteLogRelation.plainReduction_ofGeneric_eq`: interpreted in a module, the program is the
  standard reduction applied to the interpreted adversary.
* `DiscreteLogRelation.isQueryBoundP_reductionProgram`: for an adversary with at most `q` group
  operations, the program makes at most `q + 3 * FinEnum.card ι + 1` group operations. The
  handler is `GroupModel.virtualizeImpl`, with the cost certificate
  `GroupModel.costCertificate_virtualizeImpl`: one group operation for each group operation of the
  adversary, none for each equality test or coin.
* `DiscreteLogRelation.plainExperiment_ofGeneric_le_transfer`: for `g ≠ 0`, a generic relation
  adversary with at most `q` group operations succeeds with probability at most
  `((q + 3 * FinEnum.card ι + 4).choose 2 + 2) / |F|`.

## Setup cost

`GroupModel.virtualize` reads the adversary's out-of-range handles at a designated zero entry,
which `GroupModel.WellFormed` requires to be in range. The DLog table `[g, Z]` has no zero entry,
and every new table entry costs one group operation. The setup therefore costs `3 * n + 1` group
operations for `n = FinEnum.card ι`, one more than the `3 * n` of the slots alone.

## Scope

This is one instance of the transfer of generic bounds through a reduction with a cost
certificate. The general statement of T5, that a reduction written as a handler is generic
whenever its adversary is, is not proved here. The certificate bounds only the group operations
of this program. The bound is weaker than the direct bound
`DiscreteLogRelation.plainExperiment_ofGeneric_le`, `((q + FinEnum.card ι + 1).choose 2 + 1) / |F|`.
For `|F| ≥ 2 ^ 254`, `q ≤ 2 ^ 64` and `FinEnum.card ι ≤ 2 ^ 32` it is below `2 ^ (-126)`. Once
`(q + 3 * FinEnum.card ι + 4).choose 2` reaches `|F|` it is at least `1`.
-/

public section

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace DiscreteLogRelation

open GroupModel

variable {F G ι : Type}

/-- Compute `c.1 • g + c.2 • Z` from the table entries `g` at handle `0` and `Z` at handle `1`
with two scalar multiplications and one addition, and return the handle of the result. -/
@[expose] def reductionPoint (c : F × F) : OracleComp (genSpec F groupSig) Handle := do
  let uRaw ← OracleComp.lift ((genSpec F groupSig).query (.inl (.smul () c.1 0)))
  let u : Handle := uRaw
  let vRaw ← OracleComp.lift ((genSpec F groupSig).query (.inl (.smul () c.2 1)))
  let v : Handle := vRaw
  let wRaw ← OracleComp.lift ((genSpec F groupSig).query (.inl (.add () u v)))
  let w : Handle := wRaw
  pure w

/-- Allocate one zero entry by a scalar multiplication by `0`, then compute one entry
`c.1 • g + c.2 • Z` for each coefficient pair `c` with `reductionPoint`. Return the zero handle
and the handles of the computed entries. -/
@[expose] def reductionSetup [Zero F] (cs : List (F × F)) :
    OracleComp (genSpec F groupSig) (Handle × List Handle) := do
  let zRaw ← OracleComp.lift ((genSpec F groupSig).query (.inl (.smul () 0 0)))
  let z : Handle := zRaw
  let hs ← cs.mapM reductionPoint
  pure (z, hs)

/-- The reduction `DiscreteLogRelation.reduction` as a generic program on the DLog table
`[g, Z]`. It samples `x, y : ι → F` with private coins and runs `reductionSetup` on the pairs
`(x i, y i)` in the order of the enumeration of `ι`. It then runs the generic relation adversary
`A` through `GroupModel.virtualize`, on the computed entries and with the zero entry for
out-of-range handles. From the coefficients `a` of `A` it returns
`-(∑ i, a i * x i) / (∑ i, a i * y i)` when the denominator is nonzero, and `0` otherwise. -/
@[expose] def reductionProgram [FinEnum ι] [Field F] [DecidableEq F] [SampleableType F]
    (A : OracleComp (genSpec F groupSig) (ι → F)) : OracleComp (genSpec F groupSig) F := do
  let x ← (liftM ($ᵗ (ι → F)) : OracleComp (genSpec F groupSig) (ι → F))
  let y ← (liftM ($ᵗ (ι → F)) : OracleComp (genSpec F groupSig) (ι → F))
  let t ← reductionSetup (List.ofFn fun j => (x (FinEnum.equiv.symm j), y (FinEnum.equiv.symm j)))
  let a ← (virtualize (fun _ => t.1) A).run' (fun _ => t.2)
  return if ∑ i, a i * y i ≠ 0 then -(∑ i, a i * x i) / (∑ i, a i * y i) else 0

/-- Private coins leave the table unchanged. -/
private theorem runGen_liftM [CommSemiring F] [AddCommMonoid G] [Module F G] [DecidableEq G]
    {α : Type} (oa : ProbComp α) (T : Tbl (fun _ : Unit => G)) :
    runGen (Model.group G) (fun _ => id) (liftM oa : OracleComp (genSpec F groupSig) α) T =
      (fun a => (a, T)) <$> oa := by
  rw [runGen, run, QueryImpl.simulateQ_add_liftM_right]
  simp

/-- One programmed entry appends `c.1 • g`, `c.2 • Z` and their sum. -/
private theorem runGen_reductionPoint [CommSemiring F] [AddCommMonoid G] [Module F G]
    [DecidableEq G] (g Z : G) (c : F × F) (T : Tbl (fun _ : Unit => G))
    (hT : 2 ≤ (T ()).length) (hg : lookup T () 0 = g) (hZ : lookup T () 1 = Z) :
    runGen (Model.group G) (fun _ => id) (reductionPoint c) T =
      pure ((append (append T () (c.1 • g)) () (c.2 • Z) ()).length,
        append (append (append T () (c.1 • g)) () (c.2 • Z)) () (c.1 • g + c.2 • Z)) := by
  have h₁ : lookup (append T () (c.1 • g)) () 1 = Z :=
    (lookup_append_old T () _ () 1 hT).trans hZ
  have h₂ : lookup (append (append T () (c.1 • g)) () (c.2 • Z)) () (T ()).length = c.1 • g :=
    (lookup_append_old _ () _ () _ (by simp [append])).trans (lookup_append_fresh _ _ _)
  have h₃ : lookup (append (append T () (c.1 • g)) () (c.2 • Z)) ()
      (append T () (c.1 • g) ()).length = c.2 • Z :=
    lookup_append_fresh _ _ _
  unfold reductionPoint
  erw [runGen_bind, runGen_smul, pure_bind, runGen_bind, runGen_smul, pure_bind,
    runGen_bind, runGen_add, pure_bind, runGen_pure]
  simp only [hg, h₁, h₂, h₃]

/-- Programming a list of entries extends the table, and the returned handles hold
`c.1 • g + c.2 • Z` for the pairs `c` in order. -/
private theorem runGen_mapM_reductionPoint [CommSemiring F] [AddCommMonoid G] [Module F G]
    [DecidableEq G] (g Z : G) (cs : List (F × F)) (T : Tbl (fun _ : Unit => G))
    (hT : 2 ≤ (T ()).length) (hg : lookup T () 0 = g) (hZ : lookup T () 1 = Z) :
    ∃ hs T', runGen (Model.group G) (fun _ => id) (cs.mapM reductionPoint) T = pure (hs, T') ∧
      Tbl.Extends T T' ∧ (∀ h ∈ hs, h < (T' ()).length) ∧
      hs.map (lookup T' ()) = cs.map fun c => c.1 • g + c.2 • Z := by
  induction cs generalizing T with
  | nil => exact ⟨[], T, rfl, Tbl.Extends.refl T, by simp, rfl⟩
  | cons c cs ih =>
    let T₂ := append (append T () (c.1 • g)) () (c.2 • Z)
    let T₃ := append T₂ () (c.1 • g + c.2 • Z)
    have hl₂ : (T₂ ()).length = (T ()).length + 1 + 1 := by simp [T₂, append]
    have hl₃ : (T₃ ()).length = (T₂ ()).length + 1 := by simp [T₃, append]
    have he : Tbl.Extends T T₃ :=
      ((extends_append _ _ _).trans (extends_append _ _ _)).trans (extends_append _ _ _)
    obtain ⟨hs, T', hrun, hext, hlt, hmap⟩ := ih T₃ (by omega)
      ((lookup_eq_of_prefix () (he ()) 0 (by change @LT.lt ℕ _ _ _; omega)).trans hg)
      ((lookup_eq_of_prefix () (he ()) 1 (by change @LT.lt ℕ _ _ _; omega)).trans hZ)
    have hw : lookup T' () (T₂ ()).length = c.1 • g + c.2 • Z :=
      (lookup_eq_of_prefix () (hext ()) _ (by change @LT.lt ℕ _ _ _; omega)).trans
        (lookup_append_fresh _ _ _)
    have hlen := (hext ()).length_le
    have hrun' : runGen (Model.group G) (fun _ => id) (cs.mapM reductionPoint)
        (append (append (append T () (c.1 • g)) () (c.2 • Z)) () (c.1 • g + c.2 • Z)) =
        pure (hs, T') := hrun
    refine ⟨(T₂ ()).length :: hs, T', ?_, he.trans hext, ?_, ?_⟩
    · simp only [List.mapM_cons, runGen_bind, runGen_reductionPoint g Z c T hT hg hZ, pure_bind,
        hrun', runGen_pure]
      rfl
    · simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨by change @LT.lt ℕ _ _ _; omega, hlt⟩
    · simp only [List.map_cons, hmap, hw]

/-- The setup's zero entry and computed entries satisfy `GroupModel.WellFormed`, and reading the
computed entries back gives `c.1 • g + c.2 • Z` for the pairs `c` in order. -/
private theorem runGen_reductionSetup [CommSemiring F] [AddCommMonoid G] [Module F G]
    [DecidableEq G] (g Z : G) (cs : List (F × F)) :
    ∃ z hs T', runGen (Model.group G) (fun _ => id) (reductionSetup cs) (fun _ => [g, Z]) =
        pure ((z, hs), T') ∧ WellFormed (fun _ => z) (fun _ => hs) T' ∧
      readBack (fun _ => hs) T' = fun _ => cs.map fun c => c.1 • g + c.2 • Z := by
  let T₁ : Tbl (fun _ : Unit => G) := append (fun _ => [g, Z]) () 0
  obtain ⟨hs, T', hrun, hext, hlt, hmap⟩ := runGen_mapM_reductionPoint g Z cs T₁
    (by simp [T₁, append]) (by simp [T₁, append, lookup]) (by simp [T₁, append, lookup])
  have hl₁ : (T₁ ()).length = 3 := by simp [T₁, append]
  have hlen := (hext ()).length_le
  have hrun' : runGen (Model.group G) (fun _ => id) (cs.mapM reductionPoint)
      (append (fun _ => [g, Z]) () 0) = pure (hs, T') := hrun
  have hwf : WellFormed (fun _ => 2) (fun _ => hs) T' := by
    intro s
    cases s
    refine ⟨hlt, by change (2 : ℕ) < (T' ()).length; omega, ?_⟩
    exact (lookup_eq_of_prefix () (hext ()) 2 (by change @LT.lt ℕ _ _ _; omega)).trans
      (by simp [T₁, append, lookup])
  refine ⟨2, hs, T', ?_, hwf, funext fun _ => by simp [readBack, hmap]⟩
  unfold reductionSetup
  erw [runGen_bind, runGen_smul, pure_bind, runGen_bind]
  simp only [zero_smul, hrun', pure_bind, runGen_pure]
  rfl

/-- The reduction `DiscreteLogRelation.reduction`, applied to a generic relation adversary `A`
interpreted in a module, is the generic program `reductionProgram A` interpreted in the same
module. This is an equality of DLog adversaries, so the two DLog experiments are equal. The
adversary is generic, and the program is the standard reduction written as a generic program, in
one group (`groupSig`). -/
theorem plainReduction_ofGeneric_eq [FinEnum ι] [Field F] [DecidableEq F] [SampleableType F]
    [AddCommMonoid G] [Module F G] [DecidableEq G]
    (A : OracleComp (genSpec F groupSig) (ι → F)) :
    plainReduction (Adversary.ofGeneric (G := G) A) =
      DLogAdversary.ofGeneric (G := G) (reductionProgram A) := by
  funext g Z
  simp only [plainReduction, reduction, plainAdversary, Adversary.ofGeneric, StateT.run'_eq,
    map_run_plainImpl, DLogAdversary.ofGeneric, reductionProgram, runGen_bind, runGen_liftM,
    runGen_pure, bind_map_left, map_bind, map_pure]
  refine bind_congr fun x => bind_congr fun y => ?_
  obtain ⟨z, hs, T', hrun, hw, hrb⟩ := runGen_reductionSetup (F := F) g Z
    (List.ofFn fun j => (x (FinEnum.equiv.symm j), y (FinEnum.equiv.symm j)))
  have h₁ : runGen (Model.group G) (fun _ => id) A
      (fun _ => List.ofFn ((fun i => x i • g + y i • Z) ∘ FinEnum.equiv.symm)) =
      (fun r => (r.1.1, readBack r.1.2 r.2)) <$>
        runGen (Model.group G) (fun _ => id)
          ((virtualize (fun _ => z) A).run (fun _ => hs)) T' := by
    rw [← runGen_virtualize _ _ A hw, hrb, List.map_ofFn]
    rfl
  simp only [hrun, pure_bind, h₁, bind_map_left]

/-- For a generic adversary in one group (`groupSig`) with at most `q` group operations,
`reductionProgram A` makes at most `q + 3 * FinEnum.card ι + 1` group operations: none for its
coins, one for the zero entry, three for each of the `FinEnum.card ι` entries, and at most `q` for
the virtualized run of `A`, by the cost certificate `GroupModel.costCertificate_virtualizeImpl` of
its handler. Equality tests and coins are free for the adversary and for the program. -/
theorem isQueryBoundP_reductionProgram [FinEnum ι] [Field F] [DecidableEq F] [SampleableType F]
    (A : OracleComp (genSpec F groupSig) (ι → F)) (q : ℕ)
    (hq : IsQueryBoundP A (fun i => isGroupOp i = true) q) :
    IsQueryBoundP (reductionProgram A) (fun i => isGroupOp i = true)
      (q + 3 * FinEnum.card ι + 1) := by
  have hcoins (oa : ProbComp (ι → F)) :
      IsQueryBoundP (liftM oa : OracleComp (genSpec F groupSig) (ι → F))
        (fun i => isGroupOp i = true) 0 := by
    induction oa using OracleComp.inductionOn with
    | pure a => exact isQueryBoundP_pure _ a 0
    | query_bind n k ih =>
      simp only [liftM_bind]
      exact isQueryBoundP_bind_zero _ _
        ((isQueryBoundP_query_iff (spec := genSpec F groupSig) _ (.inr n) 0).2 fun h => by
          simp [isGroupOp] at h) ih
  have hpoints (cs : List (F × F)) :
      IsQueryBoundP (cs.mapM reductionPoint) (fun i => isGroupOp i = true) (3 * cs.length) := by
    induction cs with
    | nil => exact isQueryBoundP_pure _ _ _
    | cons c cs ih =>
      rw [List.mapM_cons, List.length_cons]
      refine isQueryBoundP_bind_le (n := 3) ?_
        (fun _ _ => isQueryBoundP_bind_le ih (fun _ _ => isQueryBoundP_pure _ _ 0) le_rfl)
        (by omega)
      simp only [reductionPoint, OracleComp.lift, isQueryBoundP_query_bind_iff]
      exact ⟨by simp [isGroupOp], fun _ => ⟨by simp [isGroupOp], fun _ => ⟨by simp [isGroupOp],
        fun _ => isQueryBoundP_pure _ _ _⟩⟩⟩
  unfold reductionProgram
  refine isQueryBoundP_bind_le (hcoins _) (fun x _ => ?_) (Nat.zero_add _).le
  refine isQueryBoundP_bind_le (hcoins _) (fun y _ => ?_) (Nat.zero_add _).le
  refine isQueryBoundP_bind_le (n := 3 * FinEnum.card ι + 1) (m := q) ?_ (fun t _ => ?_) (by omega)
  · unfold reductionSetup
    refine isQueryBoundP_bind_le (n := 1) (m := 3 * FinEnum.card ι) ?_
      (fun _ _ => isQueryBoundP_bind_le (hpoints _) (fun _ _ => isQueryBoundP_pure _ _ 0)
        (by simp)) (by omega)
    exact (isQueryBoundP_query_iff _ _ 1).2 fun _ => Nat.one_pos
  · refine isQueryBoundP_bind_le (n := q) (m := 0) ?_ (fun _ _ => isQueryBoundP_pure _ _ 0)
      (by omega)
    rw [StateT.run'_eq, isQueryBoundP_map_iff]
    exact (costCertificate_virtualizeImpl _).simulateQ_run
      ((isQueryBoundP_iff_isChargeBound _ _ _).1 hq) _

/-- A generic relation adversary given a finite basis and at most `q` group operations succeeds in
the plain experiment with probability at most `((q + 3 * FinEnum.card ι + 4).choose 2 + 2) / |F|`,
for a nonzero generator `g`.

The adversary is generic, in one group (`groupSig`). The bound transfers the generic DLog bound
`GroupModel.dlogExperiment_ofGeneric_le` through the standard reduction written as the generic
program `reductionProgram`: `DiscreteLogRelation.experiment_le` costs `1 / |F|`,
`plainReduction_ofGeneric_eq` identifies the reduction with the program, and
`isQueryBoundP_reductionProgram` counts its `q + 3 * FinEnum.card ι + 1` group operations. The bound
is weaker than the direct bound `plainExperiment_ofGeneric_le`. It is at least `1` once
`(q + 3 * FinEnum.card ι + 4).choose 2` reaches `|F|`. -/
theorem plainExperiment_ofGeneric_le_transfer [FinEnum ι]
    [Field F] [Fintype F] [DecidableEq F] [SampleableType F]
    [AddCommGroup G] [Module F G] [DecidableEq G]
    (g : G) (hg : g ≠ 0) (A : OracleComp (genSpec F groupSig) (ι → F))
    (q : ℕ) (hq : IsQueryBoundP A (fun i => isGroupOp i = true) q) :
    Pr{let b ← plainExperiment g (Adversary.ofGeneric (G := G) A)}[b = true] ≤
      (((q + 3 * FinEnum.card ι + 4).choose 2 + 2 : ℕ) : ℝ≥0∞) / Fintype.card F := by
  calc Pr{let b ← plainExperiment g (Adversary.ofGeneric (G := G) A)}[b = true]
      ≤ Pr{let b ← (DiffieHellman.dlogExperiment g
          (plainReduction (Adversary.ofGeneric (G := G) A)))}[b = true] + 1 / Fintype.card F :=
        experiment_le plainImpl () g hg _
    _ = Pr{let b ← (DiffieHellman.dlogExperiment g
          (DLogAdversary.ofGeneric (G := G) (reductionProgram A)))}[b = true] +
          1 / Fintype.card F := by
        rw [plainReduction_ofGeneric_eq]
    _ ≤ (((q + 3 * FinEnum.card ι + 1 + 3).choose 2 + 1 : ℕ) : ℝ≥0∞) / Fintype.card F +
          1 / Fintype.card F :=
        add_le_add (dlogExperiment_ofGeneric_le g hg _ _
          (isQueryBoundP_reductionProgram A q hq)) le_rfl
    _ = (((q + 3 * FinEnum.card ι + 4).choose 2 + 2 : ℕ) : ℝ≥0∞) / Fintype.card F := by
        rw [ENNReal.div_add_div_same, show q + 3 * FinEnum.card ι + 1 + 3 =
          q + 3 * FinEnum.card ι + 4 by omega]
        congr 1
        push_cast
        ring

end DiscreteLogRelation
