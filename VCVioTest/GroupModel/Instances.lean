/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import VCVio.CryptoFoundations.GroupModel.Tracking
public import Mathlib.Data.ZMod.Basic

/-!
# Executable checks of group-model representations

The discrete program combines inputs and uses an invalid handle. An equality query on equal
values with different representations checks that equality reads only the value projection, and
a table with a circular explanation fails `Explains`. Pairing checks exercise the target outer
product and the target linear part. A one-group program run at one sort of a pairing model
computes what it computes in the one-group model.
-/

public section

open OracleComp OracleSpec GroupModel

namespace GroupModelTest

/-- The field used by the executable examples. -/
abbrev F := ZMod 7

/-! ## Public model and morphism equations

The models and morphisms are opaque to importers, so each example closes only through its public
equation, by `simp` or by `simp only` then `rfl` across `PFam`. Each fails if its equation loses
`@[simp]` or `PFam` stops reducing at a sort for importers. -/

example {S ι : Type} (σ : Sig S) (o : σ.Lin) (P : MvPolynomial ι F) :
    (symbolic F σ ι).lin o P = P := by simp

example {S ι : Type} (σ : Sig S) (o : σ.Bil) (P Q : MvPolynomial ι F) :
    (symbolic F σ ι).bil o P Q = P * Q := by simp

example (e : F →ₗ[F] F →ₗ[F] F) (x y : F) :
    (pairingReal e).bil () x y = e x y := by
  simp only [pairingReal_bil_apply]
  rfl

example (r₁ r₂ : Coeffs F) (i j : Handle) :
    (outer F r₁ r₂).2 i j = r₁ i * r₂ j := by simp

example (xs : Unit → List F) (s : Unit) (r : Coeffs F) :
    (evHom.discrete xs).toFun s r = evRepr (xs s) r := by simp

example (e : F →ₗ[F] F →ₗ[F] F) (xs ys zs : List F) (r : Coeffs F) :
    (evHom.pairing e xs ys zs).toFun .g₁ r = evRepr xs r := by
  simp only [evHom.pairing_apply_g₁]
  rfl

example (e : F →ₗ[F] F →ₗ[F] F) (xs ys zs : List F) (r : Coeffs F) :
    (evHom.pairing e xs ys zs).toFun .g₂ r = evRepr ys r := by
  simp only [evHom.pairing_apply_g₂]
  rfl

example (e : F →ₗ[F] F →ₗ[F] F) (xs ys zs : List F) (r : CoeffsT F) :
    (evHom.pairing e xs ys zs).toFun .gₜ r = evReprT e xs ys zs r := by
  simp only [evHom.pairing_apply_gₜ]
  rfl

example {K ι : Type} [CommSemiring K] (g : Unit → K) (x : ι → K) (s : Unit) (P : MvPolynomial ι K) :
    (evalHom.discrete g x).toFun s P = evalAt (g s) x P := by simp

/-! ## Executable representations -/

/-- Two independent input basis entries. -/
@[expose] def inputs : Unit → List F := fun _ => [2, 3]

/-- Addition, scaling, invalid-handle lookup and an equality query. -/
@[expose] def program : OracleComp (genSpec F (discreteSig Unit)) (Handle × Bool) := do
  let h ← (genSpec F (discreteSig Unit)).query (Sum.inl (.add () 0 1))
  let k ← (genSpec F (discreteSig Unit)).query (Sum.inl (.smul () 3 h))
  let z ← (genSpec F (discreteSig Unit)).query (Sum.inl (.add () k 99))
  let b ← (genSpec F (discreteSig Unit)).query (Sum.inl (.eq () z k))
  pure (z, b)

/-- Execute a probability computation with the first answer at every sampling query. -/
private def firstAnswers {α : Type} (oa : ProbComp α) : α :=
  simulateQ ⟨fun _ => (pure 0 : Id _)⟩ oa

private def tracked := firstAnswers
  (runGen (tracking (Model.discrete (fun _ : Unit => F))) (fun _ => Prod.snd)
    program (trackInputs (F := F) inputs))

private def realRun := firstAnswers
  (runGen (Model.discrete (F := F) (fun _ : Unit => F)) (fun _ => id) program inputs)

-- Known answers for `program` under tracking: output `(4, true)`, then at handle 4 the value 1 with
-- coefficients `[3, 3]` and coefficient zero on the invalid handle 99. They fail if allocation,
-- `add`, `smul`, invalid-handle lookup or coefficient tracking changes.
example : tracked.1 = (4, true) := by decide
/-- The real model's table of the discrete program, pinned to its values: the tracking model's
agreement with it is `runGen_tracking_map_snd`, so only a literal can catch a wrong value. -/
example : realRun.2 () = [2, 3, 5, 1, 1] := by decide
example : (lookup tracked.2 () 4).2 = 1 := by decide
example : ((List.range 2).map (lookup tracked.2 () 4).1) = [3, 3] := by decide
example : (lookup tracked.2 () 4).1 99 = 0 := by decide

-- Ordinary imports expose the universal run-level invariant and extraction interface.
/-- The tracked output exposes coefficients through an ordinary public import. -/
theorem program_explained (z : (Handle × Bool) × Tbl (fun _ : Unit => Coeffs F × F))
    (hz : z ∈ support (runGen (tracking (Model.discrete (fun _ : Unit => F)))
      (fun _ => Prod.snd) program (trackInputs (F := F) inputs))) :
    (lookup z.2 () z.1.1).2 =
      (List.zipWith (fun c g => c • g) ((List.range 2).map (lookup z.2 () z.1.1).1)
        ((List.range 2).map fun j => (lookup z.2 () j).2)).sum := by
  have ht := explains_of_mem_support_runGen (explains_trackInputs inputs) program z hz
  exact ht.1.lookup_eq_zipWith () z.1.1

/-- The final table extends the inputs, so the extracted coefficients combine the input values. -/
theorem program_explained_by_inputs
    (z : (Handle × Bool) × Tbl (fun _ : Unit => Coeffs F × F))
    (hz : z ∈ support (runGen (tracking (Model.discrete (fun _ : Unit => F)))
      (fun _ => Prod.snd) program (trackInputs (F := F) inputs))) :
    (lookup z.2 () z.1.1).2 =
      ((List.range 2).map fun j => (lookup z.2 () z.1.1).1 j • (inputs ()).getD j 0).sum := by
  obtain ⟨ht, hp⟩ := explains_of_mem_support_runGen (explains_trackInputs inputs) program z hz
  refine (ht.lookup_eq_sum_given () z.1.1).trans (congrArg List.sum (List.map_congr_left ?_))
  intro j hj
  have hj' : j < 2 := List.mem_range.mp hj
  rw [lookup_eq_of_prefix () (hp ()) j hj']
  interval_cases j <;> rfl

/-- Two equal input values with different representations. -/
@[expose] def equalInputs : Unit → List F := fun _ => [2, 2]

/-- Compare the two inputs. -/
@[expose] def equalProgram : OracleComp (genSpec F (discreteSig Unit)) Bool :=
  (genSpec F (discreteSig Unit)).query (Sum.inl (.eq () 0 1))

example : (lookup (trackInputs (F := F) equalInputs) () 0).1 0 ≠
    (lookup (trackInputs (F := F) equalInputs) () 1).1 0 := by decide

/-- Equality in the tracking model compares values only: the inputs have different
representations, so comparing whole entries would answer `false`. -/
example : (firstAnswers (runGen (tracking (Model.discrete (fun _ : Unit => F)))
    (fun _ => Prod.snd) equalProgram (trackInputs (F := F) equalInputs))).1 = true := by decide

/-- A circular table: each entry claims the basis vector of the other handle. -/
private def circular : Tbl (fun _ : Unit => Coeffs F × F) :=
  fun _ => [(Pi.single 1 1, 3), (Pi.single 0 1, 3)]

/-- The circular table meets every field of `Explains` except `repr_given`. -/
example : (∀ s h, h ∈ [0, 1] → h < (circular s).length) ∧
    (∀ s (e : Coeffs F × F), e ∈ circular s → ∀ h, e.1 h ≠ 0 → h ∈ [0, 1]) ∧
    (∀ s (e : Coeffs F × F), e ∈ circular s → e.2 = e.1.eval (circular s)) ∧
    [0, 1].Nodup := by
  refine ⟨?_, ?_, ?_, by decide⟩
  · intro s h hh
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    cases s
    rcases hh with rfl | rfl <;> decide
  · intro s e he h hh
    simp only [circular, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · by_cases h1 : h = 1
      · simp [h1]
      · exact absurd (by simp [h1]) hh
    · by_cases h0 : h = 0
      · simp [h0]
      · exact absurd (by simp [h0]) hh
  · intro s e he
    simp only [circular, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> rw [Coeffs.eval_single] <;> rfl

/-- The circular table is not explained by its two handles. -/
example : ¬ Explains (F := F) (fun _ : Unit => [0, 1]) circular := by
  intro h
  have := congrFun (h.repr_given () 0 (by simp)) 0
  revert this
  decide

-- `pushGiven` on the tracked table allocates handle 5 with its own basis vector, no coefficient on
-- an older handle, and the given value 2. The checks fail if allocation or the recorded
-- representation changes.
private def receipt := (pushGiven (F := F) () (2 : F) : StateT _ Id Handle).run tracked.2

example : receipt.1 = 5 := by decide
example : (lookup receipt.2 () 5).1 5 = 1 := by decide
example : (lookup receipt.2 () 5).1 0 = 0 := by decide
example : (lookup receipt.2 () 5).2 = 2 := by decide

-- Pairing: the opaque tracking and real models are rewritten to executable copies through public
-- equations only, then run on `2·(2·3)` in `ZMod 7`. The checks fail if pairing or target scaling
-- uses the wrong sort or handle, or changes the value 5, the bilinear coefficient 2 at `(0, 0)`, or
-- the linear part 0.
private def pairing : F →ₗ[F] F →ₗ[F] F := LinearMap.mul F F

/-- The pairing projection theorem: the pairing tracking run, mapped to its real component, is the
pairing real run. The design note on group models names this theorem as the bridge between tracking
and real runs for pairings, and this example is its only check at the pairing models. -/
example {α : Type} (oa : OracleComp (genSpec F pairingSig) α)
    (tbl : Tbl (fun s => PFam (Coeffs F) (Coeffs F) (CoeffsT F) s × PFam F F F s)) :
    Prod.map id (mapTbl fun _ => Prod.snd) <$>
        runGen (tracking.pairing pairing) (fun _ => Prod.snd) oa tbl =
      runGen (pairingReal pairing) (fun _ => id) oa (mapTbl (fun _ => Prod.snd) tbl) :=
  runGen_tracking_map_snd.pairing pairing oa tbl

private def pairingInputs : Tbl
    (fun s => PFam (Coeffs F) (Coeffs F) (CoeffsT F) s × PFam F F F s)
  | .g₁ => [((Pi.single 0 (1 : F) : Coeffs F), (2 : F))]
  | .g₂ => [((Pi.single 0 (1 : F) : Coeffs F), (3 : F))]
  | .gₜ => []

private def pairingProgram : OracleComp (genSpec F pairingSig) Handle := do
  let h ← (genSpec F pairingSig).query (Sum.inl (.bil () 0 0))
  (genSpec F pairingSig).query (Sum.inl (.smul .gₜ 2 h))

private def pairingTracked := firstAnswers
  (runGen (tracking.pairing pairing) (fun _ => Prod.snd) pairingProgram pairingInputs)

private def pairingRealRun := firstAnswers
  (runGen (pairingReal pairing) (fun _ => id) pairingProgram
    (mapTbl (fun _ => Prod.snd) pairingInputs))

private def testOuter : Coeffs F →ₗ[F] Coeffs F →ₗ[F] CoeffsT F :=
  LinearMap.mk₂ F (fun r₁ r₂ => (0, fun i j => r₁ i * r₂ j))
    (by intro a b c; ext <;> simp [add_mul])
    (by intro c a b; ext <;> simp [mul_assoc])
    (by intro a b c; ext <;> simp [mul_add])
    (by intro c a b; ext <;> simp [mul_left_comm])

private def realExecutable : Model F pairingSig (PFam F F F) where
  lin o := o.elim
  bil _ := pairing

private theorem pairing_real_eq : pairingReal pairing = realExecutable := by
  have hl : (pairingReal pairing).lin = realExecutable.lin := by
    funext o
    exact o.elim
  have hb : (pairingReal pairing).bil = realExecutable.bil := by
    funext o
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    exact pairingReal_bil_apply pairing o x y
  exact congrArg₂ Model.mk hl hb

private def pairingExecutable : Model F pairingSig
    (fun s => PFam (Coeffs F) (Coeffs F) (CoeffsT F) s × PFam F F F s) where
  lin o := o.elim
  bil _ := (show (Coeffs F × F) →ₗ[F] (Coeffs F × F) →ₗ[F]
      (CoeffsT F × F) from
    LinearMap.mk₂ F (fun x y => (testOuter x.1 y.1, pairing x.2 y.2))
      (by intros; simp)
      (by intros; simp [pairing, mul_assoc])
      (by intros; simp)
      (by intros; simp [pairing, mul_left_comm]))

private theorem pairing_model_eq : tracking.pairing pairing = pairingExecutable := by
  have hl : (tracking.pairing pairing).lin = pairingExecutable.lin := by
    funext o
    exact o.elim
  have hb : (tracking.pairing pairing).bil = pairingExecutable.bil := by
    funext o
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    change ((free.pairing F).prod (pairingReal pairing)).bil o x y = _
    rw [Model.prod_bil_apply]
    exact congrArg₂ Prod.mk (outer_apply F x.1 y.1)
      (pairingReal_bil_apply pairing o x.2 y.2)
  exact congrArg₂ Model.mk hl hb

example : pairingTracked.1 = 1 := by decide
example : (lookup pairingTracked.2 .gₜ 1).2 = (5 : F) := by
  unfold pairingTracked
  rw [pairing_model_eq]
  exact @of_decide_eq_true _ (ZMod.decidableEq 7 _ _) rfl
example : (lookup pairingTracked.2 .gₜ 1).1.1 0 = 0 := by
  unfold pairingTracked
  rw [pairing_model_eq]
  decide
example : (lookup pairingTracked.2 .gₜ 1).1.2 0 0 = 2 := by
  unfold pairingTracked
  rw [pairing_model_eq]
  decide

/-- The real model's target table of the pairing program, pinned to its values. The literal is
built at the table's element type `PFam F F F .gₜ`, so `decide` finds its instance through
`instDecidableEqPFam`. -/
example : pairingRealRun.2 .gₜ = ([(6 : F), (5 : F)] : List (PFam F F F .gₜ)) := by
  unfold pairingRealRun
  rw [pairing_real_eq]
  decide

-- Without `instDecidableEqPFam`, `decide` finds no instance for the pinned table.
attribute [-instance] GroupModel.instDecidableEqPFam in
example : True := by
  fail_if_success
    have : pairingRealRun.2 .gₜ = ([(6 : F), (5 : F)] : List (PFam F F F .gₜ)) := by
      unfold pairingRealRun
      rw [pairing_real_eq]
      decide
  trivial

/-- `decide` separates the order of the entries: the swapped table is refuted. -/
example : pairingRealRun.2 .gₜ ≠ ([(5 : F), (6 : F)] : List (PFam F F F .gₜ)) := by
  unfold pairingRealRun
  rw [pairing_real_eq]
  decide

example : evReprT pairing [2] [3] [] (lookup pairingTracked.2 .gₜ 1).1 = 5 := by
  unfold pairingTracked
  rw [pairing_model_eq]
  refine (evReprT_apply pairing [2] [3] [] _).trans ?_
  rw [evRepr_apply]
  decide

/-- The linear part of a target representation reads the given target elements. -/
example : evReprT pairing [] [] [5] ((Pi.single 0 1 : Coeffs F), 0) = 5 := by
  rw [evReprT_apply, evRepr_apply]
  simp

/-! ## One-group programs at a sort of a pairing model

A one-group program renamed to the sort `g₂` of the real pairing model returns the outputs and the
`g₂` table it returns in the one-group model on the `g₂` table (`runGen_mapLens_group`), and the
tables of `g₁` and `gₜ` stay as they were (`runGen_mapLens_apply_of_notMem_range`). The first
evaluation fails if the renamed run stops reducing through an ordinary import (`Sig.Hom.lens` and
`Sig.Hom.discrete` are exposed) or if a renamed query reads another sort's table; the second
records the one-group values it is compared with. -/

/-- The real pairing model over the field with seven elements, pairing by multiplication. -/
def mulPairing : Model (ZMod 7) pairingSig (PFam (ZMod 7) (ZMod 7) (ZMod 7)) :=
  pairingReal (LinearMap.mul (ZMod 7) (ZMod 7))

/-- Initial tables of the real pairing model. -/
def mulPairingTable : Tbl (PFam (ZMod 7) (ZMod 7) (ZMod 7))
  | .g₁ => ([5] : List (ZMod 7))
  | .g₂ => ([1, 2] : List (ZMod 7))
  | .gₜ => ([4] : List (ZMod 7))

/-- An addition, a scaling and an equality query in one group. -/
def oneGroupProgram : OracleComp (genSpec (ZMod 7) groupSig) (Handle × Handle × Bool) := do
  let a ← (genSpec (ZMod 7) groupSig).query (.inl (.add () 0 1))
  let b ← (genSpec (ZMod 7) groupSig).query (.inl (.smul () 3 a))
  let e ← (genSpec (ZMod 7) groupSig).query (.inl (.eq () b 1))
  pure (a, b, e)

example : Prod.map id (fun tbl => (tbl .g₁, tbl .g₂, tbl .gₜ)) <$>
    runGen mulPairing (fun _ => id)
      (oneGroupProgram.mapLens
        ((Sig.Hom.discrete (fun _ => PSort.g₂) pairingSig).lens (ZMod 7) unifSpec))
      mulPairingTable =
    pure ((2, 3, true),
      (([5] : List (ZMod 7)), ([1, 2, 3, 2] : List (ZMod 7)), ([4] : List (ZMod 7)))) := rfl

example : Prod.map id (fun tbl => tbl ()) <$>
    runGen (Model.group (ZMod 7)) (fun _ => id) oneGroupProgram (fun _ => [1, 2]) =
    pure ((2, 3, true), [1, 2, 3, 2]) := rfl

end GroupModelTest
