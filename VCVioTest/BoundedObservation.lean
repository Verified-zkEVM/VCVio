/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.CryptoFoundations.PRF.Perfect
public import VCVio.OracleComp.QueryTracking.RandomOracle.SharedRouting
public import VCVioTest.ObservationBind
import VCVio.OracleComp.Constructions.SampleableType.Measure
import VCVio.OracleComp.QueryTracking.RandomOracle.ObservationBind

/-!
# Exact and almost independence against an adaptive reader

`adaptiveReader` asks for cell `0`, asks for it again, and uses the answer to choose between cells
`1` and `2`. It reads two distinct cells.

* `parityPRF` evaluates to two key bits and their parity. Any two of the three values are
  independent, so `adaptiveReader` has advantage `0` although all three values are dependent.
* `balanced` shows that one physical cell holding both bits can serve any two logical keys
  through the shared lens. The three projections together violate balance.
* `skew` is a random table whose law on any fixed pair of cells is within `1/4` of uniform, and
  `adaptiveReader` accepts it with probability `0` instead of `1/2`. A bound on fixed pairs
  therefore gives no equal bound against adaptive programs.
-/

public section

open OracleSpec OracleComp
open scoped ENNReal

namespace BoundedObservationTest

/-- Ask for cell `0` twice, then for the cell that the answer selects. -/
@[expose] def adaptiveReader : OracleComp (unifSpec + (Fin 3 →ₒ Bool)) Bool :=
  ObservationBindTest.read 0 >>= ObservationBindTest.rest

/-! ## Two key bits and their parity -/

/-- The first key bit, the second key bit, and their parity. -/
@[expose] def bit (i : Fin 3) (u : Bool × Bool) : Bool :=
  if i = 0 then u.1 else if i = 1 then u.2 else u.1 ^^ u.2

/-- The key is two uniform bits, and the output at `i` is `bit i`. -/
@[expose] def parityPRF : PRFScheme (Bool × Bool) (Fin 3) Bool where
  keygen := $ᵗ (Bool × Bool)
  eval u i := bit i u

/-- Any two of the three values are independent uniform bits. -/
theorem parity_two : IsWiseIndependent 2 (parityPRF.eval <$> parityPRF.keygen) := by
  intro s hs y
  have count : ∀ s : Finset (Fin 3), s.card ≤ 2 → ∀ y : Fin 3 → Bool,
      (Finset.univ.filter fun u => ∀ i ∈ s, bit i u = y i).card * 2 ^ s.card = 4 := by decide
  change Pr{let f ← (fun u i => bit i u) <$> ($ᵗ (Bool × Bool))}[∀ i ∈ s, f i = y i] = _
  rw [prEvent_map, SampleableType.prEvent_uniformSample, ← ENNReal.inv_pow]
  refine ENNReal.eq_inv_of_mul_eq_one_left ?_
  have h : ((_ : ℕ) : ℝ≥0∞) = _ := congrArg Nat.cast (count s hs y)
  rw [← ENNReal.mul_div_right_comm]
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_bool] at h ⊢
  push_cast at h ⊢
  rw [h]
  exact ENNReal.div_self (by simp) (by simp)

/-- The three values together are not independent. -/
example : ¬ IsWiseIndependent 3 (parityPRF.eval <$> parityPRF.keygen) := by
  intro h
  have := h Finset.univ (by decide) fun _ => true
  change Pr{let f ← (fun u i => bit i u) <$> ($ᵗ (Bool × Bool))}[∀ i ∈ _, f i = true] = _ at this
  rw [prEvent_map, SampleableType.prEvent_uniformSample, Finset.card_eq_zero.2 (by decide)] at this
  simp [eq_comm (a := (0 : ℝ≥0∞))] at this

/-- Every adaptive distinguisher that reads two cells has advantage `0`. -/
example (p : PRFScheme.PRFAdversary (Fin 3) Bool)
    (h : ReadsAtMost (R := fun _ : Fin 3 => Bool) 2 p) : parityPRF.prfAdvantage p = 0 :=
  (parityPRF.isWiseIndependent_iff_prfAdvantage_eq_zero 2).1 parity_two p h

/-- The distinct-key budget admits `adaptiveReader`, which makes three queries. -/
example : parityPRF.prfAdvantage adaptiveReader = 0 :=
  (parityPRF.isWiseIndependent_iff_prfAdvantage_eq_zero 2).1 parity_two _
    ObservationBindTest.twoKeys

/-- One key bit for every natural number: perfect for one distinct input, on an infinite domain. -/
example (p : PRFScheme.PRFAdversary ℕ Bool) (h : IsQueryBoundP p (·.isRight = true) 1) :
    PRFScheme.prfAdvantage ⟨$ᵗ Bool, fun (k : Bool) (_ : ℕ) => k⟩ p = 0 := by
  refine (PRFScheme.isWiseIndependent_iff_prfAdvantage_eq_zero _ 1).1 (fun s hs y => ?_) p
    (.of_isQueryBoundP h)
  obtain h | h := Nat.le_one_iff_eq_zero_or_eq_one.1 hs
  · simp [Finset.card_eq_zero.1 h]
  · obtain ⟨n, rfl⟩ := Finset.card_eq_one.1 h
    simp [SampleableType.prEvent_uniformSample_eq_singleton_natCard]

/-! ## Sharing one physical cell -/

section

open OracleComp.RandomOracleRouting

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

/-- The logical transcript agrees even with private sampling and repeated reads. -/
example {X : Type} (p : OracleComp (unifSpec + (Fin 3 →ₒ Bool)) X)
    (h : ReadsAtMost (R := fun _ : Fin 3 => Bool) 2 p) :
    ((view (fun _ => ()) bit <$> ($ᵗ (Unit → Bool × Bool) : ProbComp _)) >>=
      fun f => fixedTableLoggedRun p f ∅) =ᵈ
    (($ᵗ (Fin 3 → Bool) : ProbComp _) >>= fun f => fixedTableLoggedRun p f ∅) :=
  balanced.agreeOnRestrictions.loggedRun h

/-- The two lazy oracles give the same client outputs. -/
example {X : Type} (p : OracleComp (unifSpec + (Fin 3 →ₒ Bool)) X)
    (h : ReadsAtMost (R := fun _ : Fin 3 => Bool) 2 p) :
    (simulateQ (Unit →ₒ Bool × Bool).romImpl
        (p.mapLens (sharedLens (fun _ => ()) bit))).run' ∅ =ᵈ
      (simulateQ (Fin 3 →ₒ Bool).romImpl p).run' ∅ :=
  balanced.evalDistEq_run'_shared p h

/-- A two-bit key suffices for perfect bounded observation of this three-cell table. -/
@[expose] def sharedParityPRF : PRFScheme (Unit → Bool × Bool) (Fin 3) Bool where
  keygen := $ᵗ (Unit → Bool × Bool)
  eval := view (fun _ => ()) bit

example (p : PRFScheme.PRFAdversary (Fin 3) Bool)
    (h : ReadsAtMost (R := fun _ : Fin 3 => Bool) 2 p) : sharedParityPRF.prfAdvantage p = 0 :=
  (sharedParityPRF.agreeOnRestrictions_iff_prfAdvantage_eq_zero 2).mp
    balanced.agreeOnRestrictions p h

example : sharedParityPRF.prfAdvantage adaptiveReader = 0 :=
  (sharedParityPRF.agreeOnRestrictions_iff_prfAdvantage_eq_zero 2).mp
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

end

/-! ## Small distance on fixed pairs, large distance for an adaptive reader -/

/-- A table in which the cell that `adaptiveReader` reads second is always `false`. -/
@[expose] def skew (u : Bool × Bool × Bool) : Fin 3 → Bool := ![u.1, !u.1 && u.2.1, u.1 && u.2.1]

/-- Three independent cells. -/
@[expose] def flat (u : Bool × Bool × Bool) : Fin 3 → Bool := ![u.1, u.2.1, u.2.2]

/-- The output of `p` against a random table. -/
@[expose] def output {α : Type} (p : OracleComp (unifSpec + (Fin 3 →ₒ Bool)) α)
    (table : Bool × Bool × Bool → Fin 3 → Bool) : ProbComp α :=
  (fun z => z.1.1) <$> ((table <$> ($ᵗ (Bool × Bool × Bool))) >>= fun f =>
    fixedTableLoggedRun (R := fun _ : Fin 3 => Bool) p f ∅)

/-- Ask for two fixed cells. -/
@[expose] def pair (i j : Fin 3) : OracleComp (unifSpec + (Fin 3 →ₒ Bool)) (Bool × Bool) :=
  ObservationBindTest.read i >>= fun a => (a, ·) <$> ObservationBindTest.read j

private theorem output_pair (i j : Fin 3) (table : Bool × Bool × Bool → Fin 3 → Bool) :
    output (pair i j) table = (fun u => (table u i, table u j)) <$> ($ᵗ (Bool × Bool × Bool)) := by
  rw [output, bind_map_left, map_bind, map_eq_pure_bind]
  refine bind_congr fun u => ?_
  rw [fst_fst_map_fixedTableLoggedRun, completeTable_empty]
  have step (i : Fin 3) : unifFwdAnswerImpl (QueryImpl.ofFn (table u)) (.inr i) =
      pure (table u i) := rfl
  simp [pair, ObservationBindTest.read, step]

private theorem output_adaptiveReader (table : Bool × Bool × Bool → Fin 3 → Bool) :
    output adaptiveReader table =
      (fun u => table u (if table u 0 then 1 else 2)) <$> ($ᵗ (Bool × Bool × Bool)) := by
  rw [output, bind_map_left, map_bind, map_eq_pure_bind]
  refine bind_congr fun u => ?_
  rw [fst_fst_map_fixedTableLoggedRun, completeTable_empty]
  have step (i : Fin 3) : unifFwdAnswerImpl (QueryImpl.ofFn (table u)) (.inr i) =
      pure (table u i) := rfl
  cases h : table u 0 <;>
    simp [adaptiveReader, ObservationBindTest.read, ObservationBindTest.rest, step, h]

/-- Every fixed pair of cells has a law within `1/4` of uniform. -/
theorem pair_le (i j : Fin 3) :
    measureETVDist (output (pair i j) skew) (output (pair i j) flat) ≤ 1 / 4 := by
  have count : ∀ (i j : Fin 3) (A : Bool × Bool → Bool),
      (Finset.univ.filter fun u => A (skew u i, skew u j)).card ≤
          (Finset.univ.filter fun u => A (flat u i, flat u j)).card + 2 ∧
        (Finset.univ.filter fun u => A (flat u i, flat u j)).card ≤
          (Finset.univ.filter fun u => A (skew u i, skew u j)).card + 2 := by decide
  classical
  refine iSup_le fun A => ENNReal.absDiff_le_iff.2 ?_
  have mass (table : Bool × Bool × Bool → Fin 3 → Bool) : 𝒟[output (pair i j) table] A.val =
      (Finset.univ.filter fun u => decide ((table u i, table u j) ∈ A.val)).card / 8 := by
    have h := prEvent_eq_evalDist (output (pair i j) table) (· ∈ A.val) A.property.mem
    rw [Set.ofPred_mem_eq] at h
    rw [← h, output_pair, prEvent_map, SampleableType.prEvent_uniformSample]
    norm_num
  have h := count i j fun x => decide (x ∈ A.val)
  rw [mass, mass, show (1 / 4 : ℝ≥0∞) = 2 / 8 by rw [ENNReal.div_eq_div_iff] <;> norm_num,
    ENNReal.div_add_div_same, ENNReal.div_add_div_same]
  exact ⟨ENNReal.div_le_div_right (by exact_mod_cast h.1) _,
    ENNReal.div_le_div_right (by exact_mod_cast h.2) _⟩

/-- The second cell that `adaptiveReader` reads in `skew` is `false`. -/
theorem adaptiveReader_skew : Pr{let b ← output adaptiveReader skew}[b = true] = 0 := by
  rw [output_adaptiveReader, prEvent_map, SampleableType.prEvent_uniformSample_eq_zero_iff]
  decide

/-- Against three independent cells, `adaptiveReader` accepts half of the time. -/
theorem adaptiveReader_flat : Pr{let b ← output adaptiveReader flat}[b = true] = 1 / 2 := by
  rw [output_adaptiveReader, prEvent_map,
    show (1 / 2 : ℝ≥0∞) = (4 : ℕ) / (Fintype.card (Bool × Bool × Bool) : ℝ≥0∞) by
      rw [ENNReal.div_eq_div_iff] <;> norm_num,
    SampleableType.prEvent_uniformSample_eq_div_iff]
  decide

/-- The adaptive reader reaches distance `1/2`, twice the bound for fixed pairs. -/
example : 1 / 2 ≤ measureETVDist (output adaptiveReader flat) (output adaptiveReader skew) := by
  simpa [adaptiveReader_flat, adaptiveReader_skew] using
    prEvent_le_prEvent_add_measureETVDist (output adaptiveReader flat) (output adaptiveReader skew)
      (· = true) (.of_discrete)

end BoundedObservationTest
