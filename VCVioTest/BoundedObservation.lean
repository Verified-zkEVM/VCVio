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

-- Two projections have equal fibers. Adding the third exposes the parity constraint.
theorem balanced : Balanced 2 (fun _ => ()) bit :=
  (balanced_iff_card_filter_eq _ _).mpr (by decide)

example : ¬ Balanced 3 (fun _ => ()) bit := by
  rw [balanced_iff_card_filter_eq]
  decide

-- Two aliases give a uniform reply to one logical read, but cannot serve two.
example : Balanced 1 (fun _ : Bool => ()) (fun _ (u : Bool) => u) := by
  rw [balanced_iff_card_filter_eq]
  decide

example : ¬ Balanced 2 (fun _ : Bool => ()) (fun _ (u : Bool) => u) := by
  rw [balanced_iff_card_filter_eq]
  decide

-- Reusing the same field at different addresses is harmless.
example : Balanced 2 (id : Bool → Bool) (fun _ (u : Bool) => u) := by
  rw [balanced_iff_card_filter_eq]
  decide

/-- The actual adaptive theorem applies to every reader, with private sampling and repeats. -/
example {X : Type} (p : OracleComp (unifSpec + (Fin 3 →ₒ Bool)) X)
    (h : ReadsAtMost (R := fun _ : Fin 3 => Bool) 2 p) :
    ((view (fun _ => ()) bit <$> ($ᵗ (Unit → Bool × Bool) : ProbComp _)) >>=
      fun f => fixedTableLoggedRun p f ∅) =ᵈ
    (($ᵗ (Fin 3 → Bool) : ProbComp _) >>= fun f => fixedTableLoggedRun p f ∅) :=
  balanced.agreeOnRestrictions.loggedRun h

-- The reader may reach the third field. The output gap is bounded by the
-- probability of reaching it in the ideal experiment alone.
example (p : OracleComp (unifSpec + (Fin 3 →ₒ Bool)) Bool) :
    let real := view (fun _ => ()) bit <$> ($ᵗ (Unit → Bool × Bool) : ProbComp _)
    let ideal := ($ᵗ (Fin 3 → Bool) : ProbComp _)
    let run := fun f => fixedTableLoggedRun p f ∅
    measureETVDist ((fun z => z.1.1) <$> (real >>= run))
      ((fun z => z.1.1) <$> (ideal >>= run)) ≤
      Pr{let z ← ideal >>= run}[2 < (freshKeysOfLog z.1.2).card] :=
  balanced.agreeOnRestrictions.measureETVDist_le_overflow p (fun z => z.1.1)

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
  parityPRF.prfAdvantage_eq_zero_of_agreeOnRestrictions balanced.agreeOnRestrictions p h

/-- The concrete reader repeats its first call and selects a second address from the reply. -/
@[expose] def adaptiveReader : OracleComp (unifSpec + (Fin 3 →ₒ Bool)) Bool :=
  ObservationBindTest.read 0 >>= ObservationBindTest.rest

example : parityPRF.prfAdvantage adaptiveReader = 0 :=
  parityPRF.prfAdvantage_eq_zero_of_agreeOnRestrictions balanced.agreeOnRestrictions
    _ ObservationBindTest.twoKeys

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
