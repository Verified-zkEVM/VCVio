/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Tables.HiddenRelease
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Tables.HiddenRelease
import Mathlib.Data.ZMod.Basic

/-!
# Two-coordinate hidden-value release

The first coherent call is followed by a branch-dependent release. The unreleased value
can be redrawn without changing the second call's incoming substate. A query at the released
value still carries its branch trace and contributes zero to the unopened-match mass.
-/

public section

open ProbabilityTheory.UniformTable

open Matrix Quantum
open scoped BigOperators ComplexOrder

namespace SLHDSA.SHAKE128s.HiddenRelease

private def repeatedGuess (s : Unit → Bool) (_ : Unit) : List Bool :=
  if s () then [true, true] else [true]

open Classical in
/-- The table controls the multiplicity of a guess while its membership stays fixed. -/
example :
    Fintype.card Bool *
      (Finset.univ.filter (fun s : Unit → Bool => ∃ i, s i ∈ repeatedGuess s i)).card ≤
        ∑ s, ∑ i, (repeatedGuess s i).length := by
  have h := card_mul_card_any_guess_le repeatedGuess (by
    intro s i t _ v
    cases hs : s () <;> cases ht : t () <;> simp [repeatedGuess, hs, ht])
  convert h using 2
  apply congrArg Finset.card
  ext u
  simp only [Finset.mem_filter]

section TwoQueries

variable {I V H : Type*} [DecidableEq I]
variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]

/-- The incoming state at the second query. The first query uses the common base
oracle. The subsequent local instrument receives the released values and may lose
trace. The classical history is the outcome of the first instrument. -/
private noncomputable def afterRelease (initial : SubState (X × Y))
    (start : SubInstrument (X × Y) (X × Y) H) (base : X → Y)
    (opened : H → Finset I)
    (resume : H → (I → Option V) → SubInstrument (X × Y) (X × Y) Unit)
    (s : I → V) (h : H) : SubState (X × Y) :=
  (resume h (openedValues (opened h) s)).post
    ((oracleQuery base).post (start.post initial h) ()) ()

/-- The same reference run has equal unopened substates after a single-coordinate
redraw. Equality includes branch probability and any loss of trace. -/
private theorem afterRelease_update (initial : SubState (X × Y))
    (start : SubInstrument (X × Y) (X × Y) H) (base : X → Y)
    (opened : H → Finset I)
    (resume : H → (I → Option V) → SubInstrument (X × Y) (X × Y) Unit)
    (s : I → V) (h : H) (i : I) (v : V) (hi : i ∉ opened h) :
    afterRelease initial start base opened resume (Function.update s i v) h =
      afterRelease initial start base opened resume s h := by
  simp only [afterRelease, openedValues_update _ _ _ _ hi]

end TwoQueries

/-! ## Two coordinates and one release -/

private abbrev ToyAddress := Bool × Bool

private abbrev ToyRegister := ToyAddress × ZMod 2

private def toyLedger (h : Bool) : Finset Bool := if h then {false} else ∅

private def toyLocator (x : ToyAddress) : Option (Bool × Bool) := some x

private def toyFlip : ToyRegister ≃ ToyRegister :=
  (Equiv.prodCongr (Equiv.refl Bool) (Equiv.swap false true)).prodCongr (Equiv.refl (ZMod 2))

private def toyMove : ToyRegister ≃ ToyRegister :=
  (Equiv.prodCongr (Equiv.swap false true) (Equiv.refl Bool)).prodCongr (Equiv.refl (ZMod 2))

private noncomputable def toyResume (h : Bool) (visible : Bool → Option Bool) :
    SubInstrument ToyRegister ToyRegister Unit :=
  if h then
    if visible false == some true then SubInstrument.relabel toyFlip
    else SubInstrument.pure ()
  else SubInstrument.relabel toyMove

private noncomputable def toyInitial : SubState ToyRegister := SubState.basis ((false, false), 0)

private noncomputable def toyState (s : Bool → Bool) (h : Bool) : SubState ToyRegister :=
  afterRelease toyInitial (SubInstrument.uniform Bool ToyRegister) 0 toyLedger toyResume s h

/-- The middle release does not change the unopened redraw law for either coordinate.
A prior common coin determines the history and which coordinate is released. -/
private theorem toyState_update (s : Bool → Bool) (h i v : Bool) (hi : i ∉ toyLedger h) :
    toyState (Function.update s i v) h = toyState s h :=
  afterRelease_update _ _ _ _ _ _ _ _ _ hi

/-- Both locators are charged against the reference prefix's state. -/
private theorem toy_second_query_weight_le :
    (𝔼 s : Bool → Bool, ∑ h,
      (MatrixMap.conj (unopenedMatchProjector (toyLedger h) s (toyLocator ∘ Prod.fst))
        (toyState s h).matrix).trace.re) ≤
          (𝔼 s, ∑ h, (toyState s h).matrix.trace.re) / 2 := by
  simpa only [Fintype.card_bool, Nat.cast_ofNat] using
    expect_trace_unopenedMatch_le toyLedger (toyLocator ∘ Prod.fst) toyState toyState_update

private theorem toyState_true_matrix (s : Bool → Bool) :
    (toyState s true).matrix =
      (2 : ℂ)⁻¹ • (SubState.basis (((false, s false), 0) : ToyRegister)).matrix := by
  unfold toyState afterRelease
  simp only [DSubInstrument.matrix_post, oracleQuery_zero, SubInstrument.branch_pure_self,
    SubInstrument.branch_uniform_apply, Fintype.card_bool, Nat.cast_ofNat, map_smul,
    LinearMap.id_apply]
  congr 1
  change (toyResume true (openedValues (toyLedger true) s)).branch () toyInitial.matrix =
    (SubState.basis (((false, s false), 0) : ToyRegister)).matrix
  cases h : s false
  · simp [toyResume, openedValues, toyLedger, h, toyInitial]
  · have hflip : toyFlip ((false, false), 0) = ((false, true), 0) := by decide
    simp [toyResume, openedValues, toyLedger, h, toyInitial, hflip]

private theorem toyState_false_matrix (s : Bool → Bool) :
    (toyState s false).matrix =
      (2 : ℂ)⁻¹ • (SubState.basis (((true, false), 0) : ToyRegister)).matrix := by
  unfold toyState afterRelease
  simp only [DSubInstrument.matrix_post, oracleQuery_zero, SubInstrument.branch_pure_self,
    SubInstrument.branch_uniform_apply, Fintype.card_bool, Nat.cast_ofNat, map_smul,
    LinearMap.id_apply]
  congr 1
  have hmove : toyMove ((false, false), 0) = ((true, false), 0) := by decide
  simp [toyResume, toyInitial, hmove]

/-- The other branch can still query an unopened coordinate in this reference run. -/
private theorem toy_unopened_query_weight (s : Bool → Bool) (hs : s true = false) :
    (MatrixMap.conj (unopenedMatchProjector (toyLedger false) s (toyLocator ∘ Prod.fst))
      (toyState s false).matrix).trace.re = 1 / 2 := by
  classical
  rw [trace_unopenedMatchProjector, toyState_false_matrix]
  rw [Finset.sum_eq_single (((true, false), 0) : ToyRegister)]
  · have hmatch : UnopenedMatch (toyLedger false) s (some (true, false)) :=
      ⟨true, false, rfl, by simp [toyLedger], hs⟩
    simp [toyLocator, hmatch]
  · intro x _ hx
    simp [Ne.symm hx]
  · simp

/-- A matching value contributes no unopened charge once its coordinate is released. -/
theorem releasedCoordinate_not_charged (s : Bool → Bool) :
    ¬ UnopenedMatch ({false} : Finset Bool) s (some (false, s false)) := by
  simp [UnopenedMatch]

/-- On the releasing branch the second query is aimed at the exact opened value.
Excluding its locator removes the whole branch from the unopened weight. -/
private theorem toy_opened_query_weight_zero (s : Bool → Bool) :
    (MatrixMap.conj (unopenedMatchProjector (toyLedger true) s (toyLocator ∘ Prod.fst))
      (toyState s true).matrix).trace.re = 0 := by
  classical
  rw [trace_unopenedMatchProjector, toyState_true_matrix]
  apply Finset.sum_eq_zero
  intro x _
  by_cases hx : x = (((false, s false), 0) : ToyRegister)
  · subst x
    simp [toyLocator, toyLedger, releasedCoordinate_not_charged]
  · simp [Ne.symm hx]

/-- A successful read at the released coordinate retains the branch's original mass. -/
private theorem toy_releasing_branch_trace (s : Bool → Bool) :
    (toyState s true).matrix.trace.re = 1 / 2 := by
  rw [toyState_true_matrix, Matrix.trace_smul, SubState.trace_basis]
  norm_num [smul_eq_mul]

/-- The second coherent query on the selected release branch. -/
private noncomputable def toySecondQuery (s : Bool → Bool) (h : Bool) : SubState ToyRegister :=
  (oracleQuery (openOverlay 0 (fun _ => 1) toyLocator (openedValues (toyLedger h) s))).post
    (toyState s h) ()

/-- A query at a released value returns its canonical answer with the branch's half trace. -/
private theorem toySecondQuery_true_matrix (s : Bool → Bool) :
    (toySecondQuery s true).matrix =
      (2 : ℂ)⁻¹ • (SubState.basis (((false, s false), 1) : ToyRegister)).matrix := by
  rw [toySecondQuery, DSubInstrument.matrix_post, toyState_true_matrix, map_smul]
  congr 1
  have answer :
      openOverlay (0 : ToyAddress → ZMod 2) (fun _ => 1) toyLocator
        (openedValues (toyLedger true) s) (false, s false) = 1 := by
    simp [openOverlay, toyLocator, openedValues, toyLedger]
  simpa only [DSubInstrument.matrix_post, answer, zero_add] using congrArg SubState.matrix
    (post_oracleQuery_basis
      (openOverlay 0 (fun _ => 1) toyLocator (openedValues (toyLedger true) s))
      (((false, s false), 0) : ToyRegister))

/-! ## A verifier-only match -/

private def verifierAddress : ToyAddress := (true, false)

private def toyVerifier (table : ToyAddress → ZMod 2) : Bool :=
  decide (table verifierAddress = 1)

/-- The terminal verifier may first reach an unopened match. The coherent
prefix addresses stay outside the unopened event on the releasing branch. -/
example :
    ¬ UnopenedMatch (∅ : Finset Bool) (!·) (toyLocator (false, false)) ∧
    ¬ UnopenedMatch (toyLedger true) (!·) (toyLocator (false, true)) ∧
    UnopenedMatch (toyLedger true) (!·) (toyLocator verifierAddress) ∧
    toyVerifier (openOverlay 0 (fun _ => 1) toyLocator
      (openedValues (toyLedger true) (!·))) = false ∧
    toyVerifier (openOverlay 0 (fun _ => 1) toyLocator (fun i => some (!i))) = true := by
  have hone : (0 : ZMod 2) ≠ 1 := by decide
  simp [UnopenedMatch, toyLocator, toyLedger, toyVerifier, verifierAddress, openOverlay,
    openedValues, hone]

private theorem toySecondQuery_true_trace (s : Bool → Bool) :
    (toySecondQuery s true).matrix.trace.re = 1 / 2 := by
  rw [toySecondQuery_true_matrix, Matrix.trace_smul, SubState.trace_basis]
  norm_num [smul_eq_mul]

open Classical in
/-- On the same reference branch the verifier's single fixed probe has
expected matching mass at most half of the branch's unnormalized trace. -/
example :
    (𝔼 s : Bool → Bool, if UnopenedMatch (toyLedger true) s (toyLocator verifierAddress) then
      (toySecondQuery s true).matrix.trace.re else 0) ≤ 1 / 4 := by
  have h := expect_unopenedMatch_le
    (fun _ : Unit => toyLedger true)
    (fun _ : Unit => toyLocator verifierAddress)
    (fun s _ _ => (toySecondQuery s true).matrix.trace.re)
    (fun s _ _ => by rw [toySecondQuery_true_trace]; norm_num)
    (fun s _ _ i _ _ hi t off => by
      let v := t i
      rw [show t = Function.update s i v from Function.eq_update_iff.mpr ⟨rfl, off⟩]
      simp only [toySecondQuery, openedValues_update _ _ _ _ hi, toyState_update s true i v hi])
  have hbound : ((2 : ℝ)⁻¹ / 2) = 4⁻¹ := by norm_num
  simpa [Fintype.card_bool, toySecondQuery_true_trace, hbound] using h

open Classical in
/-- The final probe guesses the second coordinate using the first, which has already
been released. Its hit probability on this half-weight branch is at most one quarter. -/
example :
    (𝔼 s : Bool → Bool, if UnopenedMatch {false} s (some (true, s false))
      then (1 / 2 : ℝ) else 0) ≤ 1 / 4 := by
  classical
  have h := expect_unopenedClaim_le (fun _ : Bool → Bool => {false})
    (fun s => some (true, s false)) (fun _ => (1 / 2 : ℝ)) (fun _ => by norm_num)
    (fun s i t hi off => by
      have hne : false ≠ i := fun he => hi (he ▸ Finset.mem_singleton_self _)
      simp [off false hne]) (fun _ _ _ _ _ => rfl)
  have hquarter : ((2 : ℝ)⁻¹ / 2) = 4⁻¹ := by norm_num
  simpa [Fintype.card_bool, hquarter] using h

end SLHDSA.SHAKE128s.HiddenRelease
