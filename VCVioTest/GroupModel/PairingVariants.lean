/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import VCVio.CryptoFoundations.GroupModel.PairingSeparation
public import Mathlib.Algebra.Field.ZMod

/-! # Numerical Type 1 and Type 2 DDH separations

Multiplication over `ZMod 101`, with generator one and identity source map,
gives DDH distinguishing advantage at least `100/101` in both signatures.

Exact values of the free-model evaluations `evHom.symmPairing` and `evHom.pairingIso` over
`ZMod 101` check the coefficients on pairs of given elements and, for Type 2, the coefficients
through the source map.

The tracking projections of both signatures elaborate at these pairings, and a Type 2 tracked run
checks the coefficient of a target entry on a pair of given second-source elements.
-/

public section

open OracleComp OracleSpec DiffieHellman
open scoped ENNReal

namespace GroupModel

private theorem sub_one_div_101 : (1 : ℝ≥0∞) - 1 / 101 = 100 / 101 := by
  apply ENNReal.sub_eq_of_eq_add' (by norm_num)
  rw [← ENNReal.add_div]
  norm_num
  rw [ENNReal.div_self (by norm_num) (by norm_num)]

/-- The symmetric multiplication pairing over `ZMod 101` breaks DDH with advantage
at least `100/101`, through an ordinary public import of the separation theorem. -/
theorem ddhSymmPairingAttack_zmod_101 :
    letI : Fact (Nat.Prime 101) := ⟨by decide⟩
    letI : ∀ s, DecidableEq (SFam (ZMod 101) (ZMod 101) s) :=
      fun s => by cases s <;> exact inferInstanceAs (DecidableEq (ZMod 101))
    (100 / 101 : ℝ≥0∞) ≤ ddhAdvantage (1 : ZMod 101)
      (DDHAdversary.ofSymmPairingGeneric (LinearMap.mul (ZMod 101) (ZMod 101))
        (ddhSymmPairingAttack (ZMod 101))) := by
  let : Fact (Nat.Prime 101) := ⟨by decide⟩
  let : ∀ s, DecidableEq (SFam (ZMod 101) (ZMod 101) s) :=
    fun s => by cases s <;> exact inferInstanceAs (DecidableEq (ZMod 101))
  have h := (ddhAdvantage_ddhSymmPairingAttack_eq (LinearMap.mul (ZMod 101) (ZMod 101)) 1
    (by simp)).ge
  simpa only [ZMod.card, Nat.cast_ofNat, sub_one_div_101] using! h

/-- The identity source map and multiplication pairing over `ZMod 101` break
second-source DDH with advantage at least `100/101`. -/
theorem ddhPairingIsoAttack_zmod_101 :
    letI : Fact (Nat.Prime 101) := ⟨by decide⟩
    letI : ∀ s, DecidableEq (PFam (ZMod 101) (ZMod 101) (ZMod 101) s) :=
      fun s => by cases s <;> exact inferInstanceAs (DecidableEq (ZMod 101))
    (100 / 101 : ℝ≥0∞) ≤ ddhAdvantage (1 : ZMod 101)
      (DDHAdversary.ofPairingIsoGeneric (LinearMap.id : ZMod 101 →ₗ[ZMod 101] ZMod 101)
        (LinearMap.mul (ZMod 101) (ZMod 101)) (ddhPairingIsoAttack (ZMod 101))) := by
  let : Fact (Nat.Prime 101) := ⟨by decide⟩
  let : ∀ s, DecidableEq (PFam (ZMod 101) (ZMod 101) (ZMod 101) s) :=
    fun s => by cases s <;> exact inferInstanceAs (DecidableEq (ZMod 101))
  have h := (ddhAdvantage_ddhPairingIsoAttack_eq (LinearMap.id : ZMod 101 →ₗ[ZMod 101] ZMod 101)
    (LinearMap.mul (ZMod 101) (ZMod 101)) 1
    (by simp)).ge
  simpa only [ZMod.card, Nat.cast_ofNat, sub_one_div_101] using! h

/-! ## Free-model evaluation

Exact values of `evHom.symmPairing` and `evHom.pairingIso` over `ZMod 101`, with the
multiplication pairing and, for Type 2, the source map `2 • id`. They check evaluation on the
given lists, which the morphism laws do not fix: the laws hold for every list of given elements,
and the outer products have zero linear part. The Type 1 target value `51` fails if the target
sort drops its linear part (`44`). The Type 2 values `13` and `72` fail if the given first-source
elements are not read (`10` and `57`), and `72` also fails if the target sort drops its linear
part (`65`). -/

example : (evHom.symmPairing (LinearMap.mul (ZMod 101) (ZMod 101)) [3, 4] [7]).toFun true
    ((Pi.single 0 1, fun i j => if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 1 then 2 else 0) :
      CoeffsT (ZMod 101)) = (51 : ZMod 101) := by
  rw [evHom.symmPairing_apply_true, evReprT_apply, evRepr_apply]
  change (_ : ZMod 101) = _
  decide

example : (evHom.pairingIso ((2 : ZMod 101) • LinearMap.id) (LinearMap.mul (ZMod 101) (ZMod 101))
    [3] [5] [7]).toFun .g₁
    ((Pi.single 0 1, Pi.single 0 1) : CoeffsIso (ZMod 101)) = (13 : ZMod 101) := by
  rw [evHom.pairingIso_apply_g₁, evRepr.pairingIso_apply, evRepr_apply, evRepr_apply]
  change (_ : ZMod 101) = _
  decide

example : (evHom.pairingIso ((2 : ZMod 101) • LinearMap.id) (LinearMap.mul (ZMod 101) (ZMod 101))
    [3] [5] [7]).toFun .gₜ
    (((Pi.single 0 1, fun _ _ => 1), fun _ _ => 1) : CoeffsIsoT (ZMod 101)) =
      (72 : ZMod 101) := by
  rw [evHom.pairingIso_apply_gₜ, evReprT.pairingIso_apply, evReprT_apply, evRepr_apply]
  change (_ : ZMod 101) = _
  decide

/-! ## Tracking projections

`runGen_tracking_map_snd.symmPairing` and `runGen_tracking_map_snd.pairingIso` at the
multiplication pairing over `ZMod 101` and, for Type 2, the source map `2 • id`. No library proof
uses them, so these examples are their only check that they elaborate at concrete pairing models
through an ordinary import. Each fails if its theorem gains a hypothesis or an instance argument
that these models do not meet. -/

/-- The field of the tracking examples. -/
private abbrev K := ZMod 101

private def sourceMap : K →ₗ[K] K := (2 : K) • LinearMap.id

private def pairing : K →ₗ[K] K →ₗ[K] K := LinearMap.mul K K

/-- The Type 1 projection theorem elaborates at the symmetric multiplication pairing through an
ordinary import: the tracking run, mapped to its real component, is the real run. -/
example {α : Type} (oa : OracleComp (genSpec K symmPairingSig) α)
    (tbl : Tbl (fun s => SFam (Coeffs K) (CoeffsT K) s × SFam K K s)) :
    letI : ∀ s, DecidableEq (SFam K K s) :=
      fun s => by cases s <;> exact inferInstanceAs (DecidableEq K)
    Prod.map id (mapTbl fun _ => Prod.snd) <$>
        runGen (tracking.symmPairing pairing) (fun _ => Prod.snd) oa tbl =
      runGen (symmPairingReal pairing) (fun _ => id) oa (mapTbl (fun _ => Prod.snd) tbl) := by
  let : ∀ s, DecidableEq (SFam K K s) :=
    fun s => by cases s <;> exact inferInstanceAs (DecidableEq K)
  exact runGen_tracking_map_snd.symmPairing pairing oa tbl

/-- The Type 2 projection theorem elaborates at the source map `2 • id` and the multiplication
pairing through an ordinary import: the tracking run, mapped to its real component, is the real
run. -/
example {α : Type} (oa : OracleComp (genSpec K pairingIsoSig) α)
    (tbl : Tbl (fun s => PFam (CoeffsIso K) (Coeffs K) (CoeffsIsoT K) s × PFam K K K s)) :
    Prod.map id (mapTbl fun _ => Prod.snd) <$>
        runGen (tracking.pairingIso sourceMap pairing) (fun _ => Prod.snd) oa tbl =
      runGen (pairingIsoReal sourceMap pairing) (fun _ => id) oa
        (mapTbl (fun _ => Prod.snd) tbl) :=
  runGen_tracking_map_snd.pairingIso sourceMap pairing oa tbl

/-! ## Type 2 tracked run

The given elements are 7 in the first source sort and 3, 5 in the second. The program maps the
second-source element 3 to the first source sort (value 6) and pairs the result with 5. The opaque
tracking model is rewritten to an executable copy through public equations only, then `decide`
checks known answers.

The target entry has value 30, coefficient 1 on the pair of second-source handles `(0, 1)`, a zero
linear part and a zero first-source pair coefficient, and it evaluates to 30. No library theorem
fixes the free factor of `tracking.pairingIso`: its projection theorem is `runGen_prod_snd`, which
holds for every first factor. A free factor whose source map or pairing puts the pair coefficient
in the first-source part (evaluation 35, not 30) breaks `pairingIso_model_eq`, so this group fails
to build. -/

private def pairingIsoInputs :
    Tbl (fun s => PFam (CoeffsIso K) (Coeffs K) (CoeffsIsoT K) s × PFam K K K s)
  | .g₁ => [(((Pi.single 0 1 : Coeffs K), 0), (7 : K))]
  | .g₂ => [((Pi.single 0 1 : Coeffs K), (3 : K)), ((Pi.single 1 1 : Coeffs K), (5 : K))]
  | .gₜ => []

private def pairingIsoProgram : OracleComp (genSpec K pairingIsoSig) Handle := do
  let x ← (genSpec K pairingIsoSig).query (Sum.inl (.lin () 0))
  (genSpec K pairingIsoSig).query (Sum.inl (.bil () x 1))

/-- Execute a probability computation with the first answer at every sampling query. -/
private def firstAnswers {α : Type} (oa : ProbComp α) : α :=
  simulateQ ⟨fun _ => (pure 0 : Id _)⟩ oa

private def pairingIsoTracked := firstAnswers
  (runGen (tracking.pairingIso sourceMap pairing) (fun _ => Prod.snd) pairingIsoProgram
    pairingIsoInputs)

private def testOuterIso : CoeffsIso K →ₗ[K] Coeffs K →ₗ[K] CoeffsIsoT K :=
  LinearMap.mk₂ K (fun r₁ r₂ => ((0, fun i j => r₁.1 i * r₂ j), fun i j => r₁.2 i * r₂ j))
    (by intro a b c; ext <;> simp [add_mul])
    (by intro c a b; ext <;> simp [mul_assoc])
    (by intro a b c; ext <;> simp [mul_add])
    (by intro c a b; ext <;> simp [mul_left_comm])

private def pairingIsoExecutable : Model K pairingIsoSig
    (fun s => PFam (CoeffsIso K) (Coeffs K) (CoeffsIsoT K) s × PFam K K K s) where
  lin _ := (show (Coeffs K × K) →ₗ[K] (CoeffsIso K × K) from
    (LinearMap.inr K (Coeffs K) (Coeffs K)).prodMap sourceMap)
  bil _ := (show (CoeffsIso K × K) →ₗ[K] (Coeffs K × K) →ₗ[K] (CoeffsIsoT K × K) from
    LinearMap.mk₂ K (fun x y => (testOuterIso x.1 y.1, pairing x.2 y.2))
      (by intros; simp)
      (by intros; simp [pairing, mul_assoc])
      (by intros; simp)
      (by intros; simp [pairing, mul_left_comm]))

private theorem pairingIso_model_eq :
    tracking.pairingIso sourceMap pairing = pairingIsoExecutable := by
  have hl : (tracking.pairingIso sourceMap pairing).lin = pairingIsoExecutable.lin := by
    funext o
    apply LinearMap.ext
    intro x
    change ((free.pairingIso K).prod (pairingIsoReal sourceMap pairing)).lin o x = _
    rw [Model.prod_lin_apply]
    rfl
  have hb : (tracking.pairingIso sourceMap pairing).bil = pairingIsoExecutable.bil := by
    funext o
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    change ((free.pairingIso K).prod (pairingIsoReal sourceMap pairing)).bil o x y = _
    rw [Model.prod_bil_apply]
    refine congrArg₂ Prod.mk ((outer.pairingIso_apply K x.1 y.1).trans ?_)
      (pairingIsoReal_bil_apply sourceMap pairing o x.2 y.2)
    exact congrArg (·, fun i j => x.1.2 i * y.1 j) (outer_apply K x.1.1 y.1)
  exact congrArg₂ Model.mk hl hb

example : pairingIsoTracked.1 = 0 := by decide

example : (lookup pairingIsoTracked.2 .gₜ 0).1.2 0 1 = 1 := by
  unfold pairingIsoTracked
  rw [pairingIso_model_eq]
  decide

example : (lookup pairingIsoTracked.2 .gₜ 0).1.1.1 0 = 0 ∧
    (lookup pairingIsoTracked.2 .gₜ 0).1.1.2 0 1 = 0 := by
  unfold pairingIsoTracked
  rw [pairingIso_model_eq]
  decide

example : (lookup pairingIsoTracked.2 .gₜ 0).2 = (30 : K) := by
  unfold pairingIsoTracked
  rw [pairingIso_model_eq]
  exact @of_decide_eq_true _ (ZMod.decidableEq 101 _ _) rfl

example : evReprT.pairingIso sourceMap pairing [7] [3, 5] []
    (lookup pairingIsoTracked.2 .gₜ 0).1 = 30 := by
  unfold pairingIsoTracked
  rw [pairingIso_model_eq]
  refine (evReprT.pairingIso_apply sourceMap pairing [7] [3, 5] [] _).trans ?_
  rw [evReprT_apply, evRepr_apply]
  decide

end GroupModel
