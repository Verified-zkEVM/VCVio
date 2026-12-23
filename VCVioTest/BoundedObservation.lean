/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.OracleComp.QueryTracking.RandomOracle.SharedRouting
public import VCVio.CryptoFoundations.PRF.Perfect
public import VCVioTest.ObservationBind

/-! # Adaptive readers of two bits and their parity -/

public section
open OracleSpec OracleComp OracleComp.RandomOracleRouting

namespace BoundedObservationTest

/-- One physical cell offers three logical projections. -/
@[expose] def bit (i : Fin 3) (u : Bool × Bool) : Bool :=
  if i = 0 then u.1 else if i = 1 then u.2 else u.1 ^^ u.2

private theorem extendMask (m : Fin 3 → Bool) (j : Fin 3) :
    ∃ u : Bool × Bool, ∀ i, i ≠ j → bit i u = m i := by
  fin_cases j
  · exact ⟨(m 1 ^^ m 2, m 1), by
      intro i hi
      fin_cases i <;> simp_all [bit]
      cases m 1 <;> cases m 2 <;> rfl⟩
  · exact ⟨(m 0, m 0 ^^ m 2), by
      intro i hi
      fin_cases i <;> simp_all [bit]⟩
  · exact ⟨(m 0, m 1), by intro i hi; fin_cases i <;> simp_all [bit]⟩

private def translate (u : Bool × Bool) : Equiv.Perm (Bool × Bool) where
  toFun v := (v.1 ^^ u.1, v.2 ^^ u.2)
  invFun v := (v.1 ^^ u.1, v.2 ^^ u.2)
  left_inv v := by simp
  right_inv v := by simp

private theorem linear : ∀ i u v, bit i (translate u v) = (bit i v ^^ bit i u) := by decide

/-- Any assignment on two keys can be translated into any other assignment. -/
theorem balanced : Balanced 2 (fun _ => ()) bit := by
  intro s hs x y b
  obtain ⟨j, hj⟩ : ∃ j, j ∉ s := by
    by_contra! h
    have hfull : s = Finset.univ := Finset.eq_univ_of_forall h
    simp [hfull] at hs
  obtain ⟨u, hu⟩ := extendMask (fun i => if h : i ∈ s then x ⟨i, h⟩ ^^ y ⟨i, h⟩ else false) j
  refine ⟨translate u, fun v => forall_congr' fun i => imp_congr_right fun _ => ?_⟩
  rw [linear, hu _ (fun he => hj (he ▸ i.property)), dite_eq_left i.property]
  change (bit i.val v ^^ (x i ^^ y i)) = y i ↔ bit i.val v = x i
  generalize bit i.val v = a, x i = d, y i = c
  cases a <;> cases d <;> cases c <;> decide

/-- The actual adaptive theorem applies to every reader, with private sampling and repeats. -/
example {X : Type} (p : OracleComp (unifSpec + (Fin 3 →ₒ Bool)) X)
    (h : ReadsAtMost (R := fun _ : Fin 3 => Bool) 2 p) :
    ((view (fun _ => ()) bit <$> ($ᵗ (Unit → Bool × Bool) : ProbComp _)) >>=
      fun f => fixedTableLoggedRun p f ∅) =ᵈ
    (($ᵗ (Fin 3 → Bool) : ProbComp _) >>= fun f => fixedTableLoggedRun p f ∅) :=
  balanced.agreeOnRestrictions.loggedRun h

/-- The same layout works through the actual lazy-oracle interpreter. -/
example {X : Type} (p : OracleComp (unifSpec + (Fin 3 →ₒ Bool)) X)
    (h : ReadsAtMost (R := fun _ : Fin 3 => Bool) 2 p) :
    (simulateQ (Unit →ₒ Bool × Bool).romImpl
        (p.mapLens (sharedLens (fun _ => ()) bit))).run' ∅ =ᵈ
      (simulateQ (Fin 3 →ₒ Bool).romImpl p).run' ∅ :=
  balanced.evalDistEq_run'_shared p h

/-- A two-bit key suffices for perfect bounded observation of this three-cell table. -/
@[expose] def parityPRF : PRFScheme (Unit → Bool × Bool) (Fin 3) Bool where
  keygen := $ᵗ (Unit → Bool × Bool)
  eval := view (fun _ => ()) bit

example (p : PRFScheme.PRFAdversary (Fin 3) Bool)
    (h : ReadsAtMost (R := fun _ : Fin 3 => Bool) 2 p) : parityPRF.prfAdvantage p = 0 :=
  (parityPRF.agreeOnRestrictions_iff_prfAdvantage_eq_zero 2).mp
    balanced.agreeOnRestrictions p h

/-- The concrete reader repeats its first call and selects a second address from the reply. -/
@[expose] def adaptiveReader : OracleComp (unifSpec + (Fin 3 →ₒ Bool)) Bool :=
  ObservationBindTest.read 0 >>= ObservationBindTest.rest

example : parityPRF.prfAdvantage adaptiveReader = 0 :=
  (parityPRF.agreeOnRestrictions_iff_prfAdvantage_eq_zero 2).mp
    balanced.agreeOnRestrictions _ ObservationBindTest.twoKeys

/-- All three projections cannot be balanced at once. -/
example : ¬ Balanced 3 (fun _ => ()) bit := by
  intro h
  obtain ⟨e, he⟩ := h Finset.univ (by decide) (fun _ => false) (fun _ => true) ()
  have he' := (he (false, false)).mpr (by decide)
  have bad : ∀ u, ¬ ∀ i : (Finset.univ : Finset (Fin 3)), bit i.val u = true := by decide
  exact bad (e (false, false)) (fun i => he' i rfl)

/-- All three fields together satisfy parity. Exactly four of eight ideal tables do. -/
example : (∀ u, bit 2 u = (bit 0 u ^^ bit 1 u)) ∧
    (Finset.univ.filter (fun f : Fin 3 → Bool => f 2 = (f 0 ^^ f 1))).card = 4 := by decide

/-- Numerator of total variation with common denominator 16. -/
@[expose] def distance (i j k : Fin 3) : ℕ :=
  let read (t : Bool × Bool × Bool) :=
    let f : Fin 3 → Bool := ![t.1, t.2.1, t.2.2]
    (f i, f (if f i then k else j))
  let biased :=
    [(false, false, false), (true, false, false), (true, true, false), (false, false, true)]
  let all := (List.product [false, true] (List.product [false, true] [false, true]))
  let mass := fun v =>
    let a := 2 * (biased.map read).count v
    let b := (all.map read).count v
    (a - b) + (b - a)
  mass (false, false) + mass (false, true) + mass (true, false) + mass (true, true)

-- Fixed pairs have distance at most 1/4. A response-dependent second query reaches 1/2.
example : (∀ i j, distance i j j ≤ 4) ∧ distance 0 1 2 = 8 := by decide

end BoundedObservationTest
