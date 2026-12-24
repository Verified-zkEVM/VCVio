/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import VCVio.CryptoFoundations.GroupModel.GenericHardness
public import VCVio.CryptoFoundations.GroupModel.Game
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.NormNum.Prime

/-!
# Concrete generic adversaries for discrete logarithms and Diffie–Hellman

The discrete-logarithm adversary uses free comparisons with the generator and the zero default.
It needs no group operations and wins with probability exactly `3/5` over the field with five
elements, below the generic bound `4/5` and above the `1/5` of a blind guess, so the bound's
collision term cannot be dropped. The non-generic adversary that returns its challenge wins with
probability `1`, so the bound depends on genericity. Over every field with uniform sampling as a
module over itself, with the identity encoding, a handle adversary also wins with probability `1`
using one encoding query of the challenge and no group operation. The computational Diffie–Hellman
adversary adds the two challenges; over the field with 101 elements its bound is `12/101`.

Over a field with at least `2 ^ 254` elements, at most `2 ^ 64` group operations keep the
discrete-logarithm bound below `2 ^ (-126)`; once `(q + 3).choose 2` reaches `|F|` the bound is
at least `1`.
-/

public section

open OracleComp OracleSpec
open scoped ENNReal

namespace GroupModel

/-- Comparing the challenge with the generator and zero costs no group operations; the
resulting discrete-logarithm adversary has success probability at most `4/5`. -/
theorem dlog_generic_zmod_five :
    letI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let A : OracleComp (genSpec (ZMod 5) groupSig) (ZMod 5) := do
      let one : Bool ← (genSpec (ZMod 5) groupSig).query (.inl (.eq () 1 0))
      let zero : Bool ← (genSpec (ZMod 5) groupSig).query (.inl (.eq () 1 2))
      pure (if one = true then 1 else if zero = true then 0 else 2)
    Pr{let b ← DiffieHellman.dlogExperiment (1 : ZMod 5) (DLogAdversary.ofGeneric A)}[b = true] ≤
      (4 / 5 : ℝ≥0∞) := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  dsimp only
  apply (dlogExperiment_ofGeneric_le (1 : ZMod 5) one_ne_zero _ 0 ?_).trans
  · norm_num [ZMod.card, Nat.choose]
  · rw [OracleComp.isQueryBoundP_def]
    exact ⟨by decide, fun _ => ⟨by decide, fun _ => trivial⟩⟩

/-- The same adversary wins with probability exactly `3/5`: it answers the challenges `1` and
`0` from its comparisons and guesses `2` otherwise. -/
theorem dlog_generic_zmod_five_exact :
    letI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let A : OracleComp (genSpec (ZMod 5) groupSig) (ZMod 5) := do
      let one : Bool ← (genSpec (ZMod 5) groupSig).query (.inl (.eq () 1 0))
      let zero : Bool ← (genSpec (ZMod 5) groupSig).query (.inl (.eq () 1 2))
      pure (if one = true then 1 else if zero = true then 0 else 2)
    Pr{let b ← DiffieHellman.dlogExperiment (1 : ZMod 5) (DLogAdversary.ofGeneric A)}[b = true] =
      (3 / 5 : ℝ≥0∞) := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  intro A
  have hrun (x : ZMod 5) :
      DLogAdversary.ofGeneric (G := ZMod 5) A 1 (x • 1) =
        pure (if x = 1 then 1 else if x = 0 then 0 else 2) := by
    have hx : x • (1 : ZMod 5) = x := by simp
    rw [hx]
    change (pure (if decide (x = 1) = true then 1 else if decide (x = 0) = true then 0 else 2) :
      ProbComp (ZMod 5)) = _
    simp
  have hc : (Finset.univ.filter fun x : ZMod 5 =>
      (if x = 1 then (1 : ZMod 5) else if x = 0 then 0 else 2) = x).card = 3 := by decide
  simp only [DiffieHellman.dlogExperiment, hrun, pure_bind, prEvent_norm, decide_eq_true_eq]
  rw [SampleableType.prEvent_uniformSample, hc]
  simp [ZMod.card]

/-- The non-generic adversary that returns its challenge wins with probability `1`. -/
theorem dlog_read_challenge :
    letI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    Pr{let b ← DiffieHellman.dlogExperiment (1 : ZMod 5)
        (fun _ X => pure X : DiffieHellman.DLogAdversary (ZMod 5) (ZMod 5))}[b = true] = 1 := by
  simp [DiffieHellman.dlogExperiment]

/-- An encoding query is not generic. Take a field `F` with uniform sampling as a module over
itself, the generator `1` and the identity encoding: the encoding of the challenge handle is the
challenge `x • 1 = x` itself. A handle adversary with one encoding query and no group operation,
read as a discrete-logarithm adversary, therefore wins with probability `1` over every such field.
On the same group, `GroupModel.dlogExperiment_ofGeneric_le` bounds every generic adversary with `q`
group operations by `((q + 3).choose 2 + 1) / |F|`, so at deployed sizes every such adversary
succeeds with probability below `2 ^ (-126)` (`GroupModel.dlog_generic_lt_inv_two_pow_126`). This
fails if `GroupModel.HandleAdversary.run` stops placing the challenge at handle `1`, or if
`GroupModel.encImpl` stops encoding the entry the handle reads. -/
theorem dlog_encoding_query {F : Type} [Field F] [DecidableEq F] [SampleableType F] :
    let Ω := spec F groupSig + (encSpec (fun _ : Unit => F) +
      (unifSpec + handleSpec (S := Unit) Empty (fun _ => Unit)))
    let A : HandleAdversary F groupSig (fun _ => F) Unit Empty (fun _ => Unit) F := fun _ => do
      let x ← Ω.query (.inr (.inl ((), 1)))
      pure ⟨x, fun _ => []⟩
    let B : DiffieHellman.DLogAdversary F F := fun g X =>
      (fun z => z.1.data) <$> A.run (Model.group F) (fun _ => id)
        (QueryImpl.ofLift unifSpec ProbComp) ⟨fun q => q.data.elim⟩ ⟨(), fun _ => [g, X]⟩
    (∀ input, IsQueryBoundP (A input) (fun i => isGroupOp i = true) 0) ∧
      Pr{let b ← DiffieHellman.dlogExperiment (1 : F) B}[b = true] = 1 := by
  intro Ω A B
  refine ⟨fun _ => ?_, ?_⟩
  · rw [OracleComp.isQueryBoundP_def]
    exact ⟨by simp [isGroupOp]; rfl, fun _ => trivial⟩
  · have hB (g X : F) : B g X = pure X := rfl
    simp [DiffieHellman.dlogExperiment, hB]

/-- Adding the two challenges costs one group operation; the generic CDH bound evaluates to
`12/101` over the field with 101 elements. -/
theorem cdh_generic_zmod_101 :
    letI : Fact (Nat.Prime 101) := ⟨by norm_num⟩
    let A : OracleComp (genSpec (ZMod 101) groupSig) Handle :=
      (genSpec (ZMod 101) groupSig).query (.inl (.add () 1 2))
    Pr{let b ← DiffieHellman.cdhExperiment (1 : ZMod 101) (CDHAdversary.ofGeneric A)}[b = true] ≤
      (12 / 101 : ℝ≥0∞) := by
  let : Fact (Nat.Prime 101) := ⟨by norm_num⟩
  dsimp only
  apply (cdhExperiment_ofGeneric_le (1 : ZMod 101) one_ne_zero _ 1 ?_).trans
  · norm_num [ZMod.card, Nat.choose]
  · apply (OracleComp.isQueryBoundP_def (spec := genSpec (ZMod 101) groupSig) _ _ _).2
    exact ⟨by decide, fun _ => trivial⟩

/-- At deployed sizes the discrete-logarithm bound is small: over a field with at least
`2 ^ 254` elements, a generic adversary with at most `2 ^ 64` group operations succeeds with
probability below `2 ^ (-126)`, since `(2 ^ 64 + 3).choose 2 + 1 = 2 ^ 127 + 5 * 2 ^ 63 + 4` is
below `2 ^ 128`. This fails if the numerator of the bound of
`GroupModel.dlogExperiment_ofGeneric_le` at `q = 2 ^ 64` reaches `2 ^ 128`, for example if its
collision term doubles. -/
theorem dlog_generic_lt_inv_two_pow_126 {F G : Type} [Field F] [Fintype F] [DecidableEq F]
    [SampleableType F] [AddCommGroup G] [Module F G] [DecidableEq G]
    (hF : 2 ^ 254 ≤ Fintype.card F) (g : G) (hg : g ≠ 0)
    (A : OracleComp (genSpec F groupSig) F) (q : ℕ) (hq : q ≤ 2 ^ 64)
    (hA : IsQueryBoundP A (fun i => isGroupOp i = true) q) :
    Pr{let b ← DiffieHellman.dlogExperiment g (DLogAdversary.ofGeneric (G := G) A)}[b = true] <
      (2 ^ 126 : ℝ≥0∞)⁻¹ := by
  have hN : (q + 3).choose 2 + 1 < 2 ^ 128 :=
    (Nat.add_le_add_right (Nat.choose_le_choose 2 (Nat.add_le_add_right hq 3)) 1).trans_lt
      (by norm_num [Nat.choose_two_right])
  refine (dlogExperiment_ofGeneric_le g hg A q hA).trans_lt (ENNReal.div_lt_of_lt_mul ?_)
  calc ((((q + 3).choose 2 + 1 : ℕ)) : ℝ≥0∞) < 2 ^ 128 := by exact_mod_cast hN
    _ = (2 ^ 126)⁻¹ * 2 ^ 254 := by
      rw [show (2 : ℝ≥0∞) ^ 254 = 2 ^ 126 * 2 ^ 128 by rw [← pow_add], ← mul_assoc,
        ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
    _ ≤ (2 ^ 126)⁻¹ * Fintype.card F := by
      gcongr
      exact_mod_cast hF

/-- The boundary of `GroupModel.dlog_generic_lt_inv_two_pow_126`: once `(q + 3).choose 2`
reaches `|F|`, the expression `((q + 3).choose 2 + 1) / |F|` bounding
`GroupModel.dlogExperiment_ofGeneric_le` is at least `1`, so the bound says nothing there. It
checks this boundary case of the bound on its expression. -/
theorem one_le_dlog_generic_bound {F : Type} [Fintype F] (q : ℕ)
    (h : Fintype.card F ≤ (q + 3).choose 2) :
    1 ≤ (((q + 3).choose 2 + 1 : ℕ) : ℝ≥0∞) / Fintype.card F := by
  rw [ENNReal.le_div_iff_mul_le (Or.inr (by simp)) (Or.inl (ENNReal.natCast_ne_top _)), one_mul]
  exact_mod_cast h.trans (Nat.le_succ _)

end GroupModel
