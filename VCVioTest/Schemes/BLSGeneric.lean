/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import VCVio.Schemes.BLS.Generic.Security
public import VCVio.Schemes.BLS.Generic.ReductionCost
public import VCVio.CryptoFoundations.GroupModel.GenericDLog11
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.NormNum.Prime

/-! # Generic BLS translation and Type 3 DLog regression tests

A handle adversary hashes and signs one message, computes a pairing and a target equality,
and returns a scaled signature on a different message. Tests check its separate
query budgets and exact forgetful translation. The scalar-recovery fixture instantiates the
independent generic DLog bound numerically over the field with 101 elements. Over the field
with 191 elements, an adversary making no queries meets the unconditional BLS bound at
`175/191`, below one, so the bound says something once the field exceeds `4Q² + 12Q + 15`.

Over a field with at least `2 ^ 254` elements, when every element of `G₁` is a multiple of `g₁`
and the pairing of `g₁` and `g₂` is nonzero, at most `2 ^ 64` group operations, `2 ^ 64` hash
queries and `2 ^ 64` signing queries keep the BLS advantage below `2 ^ (-117)`. The same holds at
`ZMod r` for the order `r` of the BLS12-381 scalar field, with the primality of `r` as a
hypothesis.
-/

public section

open OracleComp OracleSpec GroupModel GroupModel.Interaction GroupModel.LinearFunctional
open scoped ENNReal

namespace BLSGenericTest

attribute [local implicit_reducible] spec handleSpec

/-- The field used by the concrete generic-group fixtures. -/
abbrev K := ZMod 101

/-- The regression field has prime cardinality. -/
local instance prime101 : Fact (Nat.Prime 101) := ⟨by decide⟩
/-- Sampling uses the direct finite representation without enumerating a field at load time. -/
local instance sampleField : SampleableType K := inferInstanceAs (SampleableType (Fin 101))

/-- Hash and sign `false`, exercise the target group, and return a scaled signature on `true`. -/
@[expose] def scaledSignature : BLS.Generic.Adversary K Bool := fun _ => do
  let hashed ← (BLS.Generic.adversarySpec K Bool).query
    (.inr (.inr (.inr ⟨.inl false, fun _ => []⟩)))
  let signed ← (BLS.Generic.adversarySpec K Bool).query
    (.inr (.inr (.inr ⟨.inr false, fun _ => []⟩)))
  let t ← (BLS.Generic.adversarySpec K Bool).query
    (.inl (.bil () ((hashed.groups .g₁).headD 0) 1))
  let same : Bool ← (BLS.Generic.adversarySpec K Bool).query (.inl (.eq .gₜ t t))
  let sig ← (BLS.Generic.adversarySpec K Bool).query
    (.inl (.smul .g₁ (if same then 2 else 3) ((signed.groups .g₁).headD 0)))
  return ⟨true, fun | .g₁ => [sig] | .g₂ => [] | .gₜ => []⟩

/-- Pairing and scaling cost two group operations; target equality is free. -/
theorem scaledSignature_group_budget (input : Message Unit (fun _ : PSort => Handle)) :
    IsQueryBoundP (scaledSignature input) (fun i => isGroupOp i = true) 2 := by
  simp [scaledSignature, isGroupOp, GroupModel.Query.isOp]

/-- The explicit program makes one direct hash request. -/
theorem scaledSignature_hash_budget (input : Message Unit (fun _ : PSort => Handle)) :
    IsQueryBoundP (scaledSignature input) BLS.Generic.IsHashQuery 1 := by
  simp [scaledSignature, BLS.Generic.IsHashQuery]

/-- The explicit program makes one signing request. -/
theorem scaledSignature_sign_budget (input : Message Unit (fun _ : PSort => Handle)) :
    IsQueryBoundP (scaledSignature input) BLS.Generic.IsSignQuery 1 := by
  simp [scaledSignature, BLS.Generic.IsSignQuery]

/-- Real execution queries the two BLS oracles and returns twice the signing reply. -/
theorem scaledSignature_real_main (pk : K × K) :
    (scaledSignature.toUnforgeableAdversary (LinearMap.mul K K) 1 1).main pk = (do
      let _ ← (weightedInterfaceSpec Bool Bool K).query (.inl (.inr false))
      let sig : K ← (weightedInterfaceSpec Bool Bool K).query (.inr false)
      pure (true, (2 : K) • sig)) := by
  simp only [BLS.Generic.Adversary.toUnforgeableAdversary, lookupMessage,
    List.headD_eq_head?_getD, List.head?_map, HandleAdversary.run, run, scaledSignature,
    add_apply_inr, add_apply_inl, bind_pure_comp, simulateQ_bind, simulateQ_query,
    OracleQuery.input_query, OracleQuery.cont_query, QueryImpl.add_apply_inr, id_map,
    QueryImpl.add_apply_inl, impl, lookup, List.getD_eq_getElem?_getD, id_eq, decide_true,
    LawfulMonadStateOf.get_map_const, map_pure, simulateQ_map, ite_smul, pure_bind,
    ↓dreduceIte, ↓reduceIte, BLS.Generic.initialInput, StateT.run_bind, StateT.run_map,
    map_bind, Functor.map_map, List.head?_cons, Option.map_some, Option.getD_some, smul_eq_mul]
  unfold liftGame BLS.Generic.oracle
  simp [StateT.run, lookupMessage, pushGroups, push, append, pairingSig, PFam]
  rfl

/-- The translated certificate forgets to the same real BLS adversary through ordinary imports. -/
theorem scaledSignature_forget :
    (scaledSignature.toAlgebraic
      (LinearMap.mul K K) 1 1).toUnforgeableAdversary =
      scaledSignature.toUnforgeableAdversary (LinearMap.mul K K) 1 1 :=
  BLS.Generic.Adversary.toAlgebraic_toUnforgeableAdversary _ _ _ _

/-- The pairing fixture enters the original BLS advantage through the algebraic theorem. -/
theorem scaledSignature_algebraic_bound :
    SignatureAlg.unforgeableAdvantage (ProbCompRuntime.rom (Bool →ₒ K))
      (scaledSignature.toUnforgeableAdversary (LinearMap.mul K K) 1 1) ≤
      Pr{let b ← DLog11.experiment (1 : K) 1 (BLS.goodReduction
      (scaledSignature.toAlgebraic (LinearMap.mul K K) 1 1))}[b = true] +
      Pr{let b ← DLog11.experiment (1 : K) 1 (BLS.badReduction
      (scaledSignature.toAlgebraic (LinearMap.mul K K) 1 1))}[b = true] +
      1 / 101 := by
  simpa only [ZMod.card, Nat.cast_ofNat] using
    BLS.unforgeableAdvantage_le_of_generic_algebraic
    scaledSignature (LinearMap.mul K K) 1 1
    (by simpa only [smul_eq_mul, mul_one] using
      (show Function.Surjective (fun x : K => x) from fun x => ⟨x, rfl⟩))
    (by simpa only [LinearMap.mul_apply', one_mul] using (one_ne_zero : (1 : K) ≠ 0))

/-- One target-group operation gives the common-exponent bound `15/101` in `DLog11`. -/
theorem dlog11_pairing_bound :
    let A : OracleComp (genSpec K pairingSig) K := do
      let _ ← (genSpec K pairingSig).query (.inl (.bil () 1 1))
      pure 0
    Pr{let b ← (DLog11.experiment (1 : K) 1
        (DLog11.Adversary.ofGeneric (LinearMap.mul K K) A))}[b = true] ≤ (15 / 101 : ℝ≥0∞) := by
  dsimp only
  apply (DLog11.experiment_ofGeneric_le_of_total
    (LinearMap.mul K K) 1 1
    (by simpa only [LinearMap.mul_apply', one_mul] using (one_ne_zero : (1 : K) ≠ 0))
    _ 1 ?_).trans
  · norm_num [ZMod.card, Nat.choose]
  · rw [OracleComp.isQueryBoundP_def]
    exact ⟨by decide, fun _ => trivial⟩

/-- The concrete adversary's good reduction spends at most seven group operations. -/
theorem scaledSignature_goodProgram_budget :
    IsQueryBoundP (BLS.Generic.goodProgram scaledSignature)
      (fun i => isGroupOp i = true) 7 :=
  BLS.Generic.isQueryBoundP_goodProgram scaledSignature 2 1 1
    (scaledSignature_group_budget _) (scaledSignature_hash_budget _)
    (scaledSignature_sign_budget _)

/-- The concrete adversary's bad reduction spends at most fourteen group operations. -/
theorem scaledSignature_badProgram_budget :
    IsQueryBoundP (BLS.Generic.badProgram scaledSignature)
      (fun i => isGroupOp i = true) 14 :=
  BLS.Generic.isQueryBoundP_badProgram scaledSignature 2 1 1
    (scaledSignature_group_budget _) (scaledSignature_hash_budget _)
    (scaledSignature_sign_budget _)

/-- Repeated replies remain separate coefficient positions, including zero-valued receipts. -/
theorem repeatedReceipts_coefficients :
    let st := BLS.Generic.initialReductionState (F := K) (M := Bool) 1 1
    let st' := BLS.Generic.reductionReceive
      (BLS.Generic.reductionReceive st false false 7) true false 8
    let scaled := Pairing.step (0 : K →ₗ[K] K →ₗ[K] K) (.smul .g₁ 2 3) st'.metadata
    (explain scaled.2.1 (⟨(), fun | false => [scaled.1] | true => []⟩ :
      Message Unit (fun _ : Bool => Handle))).coefficients false = [[0, 0, 0, 2]] := by
  simp [BLS.Generic.initialReductionState, BLS.Generic.reductionReceive,
    Pairing.step, receive, receiveAt, groupStep, explain, trackInputs, append, lookup]

/-- The good algebraic reduction agrees with its generic program on arbitrary challenge points. -/
theorem scaledSignature_goodReduction (X Y : K) :
    BLS.goodReduction (scaledSignature.toAlgebraic
      (LinearMap.mul K K) 1 1) 1 X 1 Y =
      DLog11.Adversary.ofGeneric (LinearMap.mul K K)
        (BLS.Generic.goodProgram scaledSignature) 1 X 1 Y :=
  BLS.Generic.goodReduction_toAlgebraic _ _ _ _ _ _

/-- The bad algebraic reduction agrees with its generic program, including sampled signing keys. -/
theorem scaledSignature_badReduction (X Y : K) :
    BLS.badReduction (scaledSignature.toAlgebraic
      (LinearMap.mul K K) 1 1) 1 X 1 Y =
      DLog11.Adversary.ofGeneric (LinearMap.mul K K)
        (BLS.Generic.badProgram scaledSignature) 1 X 1 Y :=
  BLS.Generic.badReduction_toAlgebraic _ _ _ _ _ _

section Idle

/-- A prime field with more elements than the bound's numerator at zero budgets, `175`. -/
local instance prime191 : Fact (Nat.Prime 191) := ⟨by norm_num⟩
/-- Sampling uses the direct finite representation without enumerating a field at load time. -/
local instance sampleField191 : SampleableType (ZMod 191) :=
  inferInstanceAs (SampleableType (Fin 191))

/-- Return a signature handle on `true` without any query. -/
@[expose] def idle : BLS.Generic.Adversary (ZMod 191) Bool := fun _ =>
  pure ⟨true, fun | .g₁ => [0] | .g₂ => [] | .gₜ => []⟩

/-- The unconditional bound is below one here: at zero budgets `Q = 5`, and the bound is
`175/191`. -/
theorem idle_generic_bound :
    SignatureAlg.unforgeableAdvantage (ProbCompRuntime.rom (Bool →ₒ ZMod 191))
      (idle.toUnforgeableAdversary (LinearMap.mul (ZMod 191) (ZMod 191)) 1 1) ≤
      (175 / 191 : ℝ≥0∞) := by
  simpa only [ZMod.card, Nat.reduceAdd, Nat.reduceMul, Nat.reducePow, Nat.cast_ofNat] using
    BLS.unforgeableAdvantage_le_generic idle (LinearMap.mul (ZMod 191) (ZMod 191)) 1 1
      (by simpa only [smul_eq_mul, mul_one] using
        (show Function.Surjective (fun x : ZMod 191 => x) from fun x => ⟨x, rfl⟩))
      (by simpa only [LinearMap.mul_apply', one_mul] using (one_ne_zero : (1 : ZMod 191) ≠ 0))
      0 0 0 (by simp [idle]) (by simp [idle]) (by simp [idle])

end Idle

/-- At deployed sizes the unconditional BLS bound is small: over a field with at least
`2 ^ 254` elements, a generic Type 3 forger with at most `2 ^ 64` group operations, `2 ^ 64` hash
queries and `2 ^ 64` signing queries has ROM advantage below `2 ^ (-117)`. The hypotheses are
those of `BLS.unforgeableAdvantage_le_generic`: every element of `G₁` is a multiple of `g₁`, and
the pairing of `g₁` and `g₂` is nonzero. Here `Q = 5 + q + 3 * qH + 4 * qS ≤ 2 ^ 67 + 5`, so
`4 * Q ^ 2 + 12 * Q + 15 ≤ 2 ^ 136 + 52 * 2 ^ 67 + 175 < 2 ^ 137`. At `|F| = 2 ^ 254` and full
budgets the bound's expression exceeds `2 ^ (-118)`. The budgets of `2 ^ 64` are a choice of this
test. The BLS12-381 scalar field has prime order `r` with `2 ^ 254 < r < 2 ^ 255`, and
`BLSGenericTest.bls12381_generic_lt_inv_two_pow_117` applies this theorem at `ZMod r`. This fails
if the numerator of the bound of `BLS.unforgeableAdvantage_le_generic` at these budgets reaches
`2 ^ 137`, for example if its constant `4` doubles, or if the weights of `q`, `qH` and `qS` in
`Q`, which sum to `8`, sum to `12` or more. -/
theorem bls_generic_lt_inv_two_pow_117 {F M G₁ G₂ Gₜ : Type}
    [Field F] [Fintype F] [SampleableType F]
    [AddCommGroup G₁] [Module F G₁] [SampleableType G₁]
    [AddCommGroup G₂] [Module F G₂]
    [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Gₜ] [DecidableEq M]
    [DecidableEq G₁] [DecidableEq G₂]
    (hF : 2 ^ 254 ≤ Fintype.card F) (A : BLS.Generic.Adversary F M)
    (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    (hg₁ : Function.Surjective (· • g₁ : F → G₁)) (he : e g₁ g₂ ≠ 0)
    (q qH qS : ℕ) (hq₀ : q ≤ 2 ^ 64) (hqH₀ : qH ≤ 2 ^ 64) (hqS₀ : qS ≤ 2 ^ 64)
    (hq : IsQueryBoundP (A BLS.Generic.reductionInput) (fun i => isGroupOp i = true) q)
    (hqH : IsQueryBoundP (A BLS.Generic.reductionInput) BLS.Generic.IsHashQuery qH)
    (hqS : IsQueryBoundP (A BLS.Generic.reductionInput) BLS.Generic.IsSignQuery qS) :
    SignatureAlg.unforgeableAdvantage (ProbCompRuntime.rom (M →ₒ G₁))
      (A.toUnforgeableAdversary e g₁ g₂) < (2 ^ 117 : ℝ≥0∞)⁻¹ := by
  have hQ : 5 + q + 3 * qH + 4 * qS ≤ 2 ^ 67 + 5 := by omega
  have hN : 4 * (5 + q + 3 * qH + 4 * qS) ^ 2 + 12 * (5 + q + 3 * qH + 4 * qS) + 15 < 2 ^ 137 :=
    (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hQ 2))
      (Nat.mul_le_mul_left 12 hQ)) 15).trans_lt (by norm_num)
  refine (BLS.unforgeableAdvantage_le_generic A e g₁ g₂ hg₁ he q qH qS hq hqH hqS).trans_lt
    (ENNReal.div_lt_of_lt_mul' ?_)
  rw [← div_eq_mul_inv, ENNReal.lt_div_iff_mul_lt (by simp) (by simp)]
  exact_mod_cast (by omega : (4 * (5 + q + 3 * qH + 4 * qS) ^ 2 +
    12 * (5 + q + 3 * qH + 4 * qS) + 15) * 2 ^ 117 < Fintype.card F)

section BLS12381

/-- The order `r` of the BLS12-381 scalar field,
`0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001`. -/
abbrev bls12381Order : ℕ :=
  52435875175126190479447740508185965837690552500527637822603658699938581184513

/-- Sampling uses the direct finite representation without enumerating a field at load time. -/
local instance sampleFieldBLS12381 : SampleableType (ZMod bls12381Order) :=
  inferInstanceAs (SampleableType (Fin bls12381Order))

/-- `BLSGenericTest.bls_generic_lt_inv_two_pow_117` at the BLS12-381 scalar field `ZMod r`, with
`r = BLSGenericTest.bls12381Order`: a generic Type 3 forger with at most `2 ^ 64` group
operations, `2 ^ 64` hash queries and `2 ^ 64` signing queries has ROM advantage below
`2 ^ (-117)`. The primality of `r` is a hypothesis, `hr`, not proved here. The field structure
of `ZMod r` comes from it. The other hypotheses are those of
`BLS.unforgeableAdvantage_le_generic`: every element of `G₁` is a multiple of `g₁`, and the
pairing of `g₁` and `g₂` is nonzero. The field size hypothesis `2 ^ 254 ≤ r` is discharged by
`ZMod.card` and `norm_num`. This fails if `BLSGenericTest.bls12381Order` is below `2 ^ 254`, or
if `ZMod r` stops getting its field instance from `Fact (Nat.Prime r)`. -/
theorem bls12381_generic_lt_inv_two_pow_117 (hr : Nat.Prime bls12381Order)
    {M G₁ G₂ Gₜ : Type}
    [AddCommGroup G₁] [Module (ZMod bls12381Order) G₁] [SampleableType G₁]
    [AddCommGroup G₂] [Module (ZMod bls12381Order) G₂]
    [AddCommGroup Gₜ] [Module (ZMod bls12381Order) Gₜ] [DecidableEq Gₜ] [DecidableEq M]
    [DecidableEq G₁] [DecidableEq G₂]
    (A : BLS.Generic.Adversary (ZMod bls12381Order) M)
    (e : G₁ →ₗ[ZMod bls12381Order] G₂ →ₗ[ZMod bls12381Order] Gₜ) (g₁ : G₁) (g₂ : G₂)
    (hg₁ : Function.Surjective (· • g₁ : ZMod bls12381Order → G₁)) (he : e g₁ g₂ ≠ 0)
    (q qH qS : ℕ) (hq₀ : q ≤ 2 ^ 64) (hqH₀ : qH ≤ 2 ^ 64) (hqS₀ : qS ≤ 2 ^ 64)
    (hq : IsQueryBoundP (A BLS.Generic.reductionInput) (fun i => isGroupOp i = true) q)
    (hqH : IsQueryBoundP (A BLS.Generic.reductionInput) BLS.Generic.IsHashQuery qH)
    (hqS : IsQueryBoundP (A BLS.Generic.reductionInput) BLS.Generic.IsSignQuery qS) :
    letI : Fact (Nat.Prime bls12381Order) := ⟨hr⟩
    SignatureAlg.unforgeableAdvantage (ProbCompRuntime.rom (M →ₒ G₁))
      (A.toUnforgeableAdversary e g₁ g₂) < (2 ^ 117 : ℝ≥0∞)⁻¹ := by
  let : Fact (Nat.Prime bls12381Order) := ⟨hr⟩
  exact bls_generic_lt_inv_two_pow_117 (by rw [ZMod.card]; norm_num) A e g₁ g₂ hg₁ he q qH qS
    hq₀ hqH₀ hqS₀ hq hqH hqS

end BLS12381

/-- The boundary of `BLSGenericTest.bls_generic_lt_inv_two_pow_117`: with
`Q = 5 + q + 3 * qH + 4 * qS`, once `|F|` is at most `4 * Q ^ 2 + 12 * Q + 15`, the expression
`(4 * Q ^ 2 + 12 * Q + 15) / |F|` bounding `BLS.unforgeableAdvantage_le_generic` is at least
`1`, so the bound says nothing there. It checks this boundary case of the bound on its
expression. -/
theorem one_le_bls_generic_bound {F : Type} [Fintype F] (q qH qS : ℕ)
    (h : Fintype.card F ≤
      4 * (5 + q + 3 * qH + 4 * qS) ^ 2 + 12 * (5 + q + 3 * qH + 4 * qS) + 15) :
    1 ≤ ((4 * (5 + q + 3 * qH + 4 * qS) ^ 2 +
      12 * (5 + q + 3 * qH + 4 * qS) + 15 : ℕ) : ℝ≥0∞) / Fintype.card F := by
  rw [ENNReal.le_div_iff_mul_le (by simp) (by simp), one_mul]
  exact_mod_cast h

end BLSGenericTest
