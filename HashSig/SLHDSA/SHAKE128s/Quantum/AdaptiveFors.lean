/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.ForsCoverage
public import HashSig.SLHDSA.SHAKE128s.Proof.Hashing
public import VCVio.Quantum.Oracle.Compressed.Size
public import QuantumFoundations.MatrixMap.OpNorm

/-!
# An honest digest read in the adaptive FORS game

The signer decompresses its selected cell, reads the answer and recompresses the cell.
The event is a newly covered candidate at another address. Its answer set can depend on
the complete prior ledger and on every other cell of the compressed database.
-/

@[expose] public section

open Quantum Matrix
open scoped Matrix.Norms.L2Operator

namespace SLHDSA.SHAKE128s.AdaptiveFors

open ForsCoverage

/-- Add all fourteen revealed leaves at the signing digest's actual instance. -/
def disclose (d : Disclosures) (v : View) : Disclosures := fun i j =>
  if i = v.1 then insert (v.2 j) (d i j) else d i j

/-- The leaf positions at which a candidate still needs a disclosure. -/
def missing (d : Disclosures) (v : View) : Finset Tree :=
  Finset.univ.filter fun j => v.2 j ∉ d v.1 j

/-- One signing disclosure completes a previously uncovered candidate exactly when it picks
the candidate's instance and hits every missing position. -/
theorem completion_iff {d : Disclosures} {v s : View} (h : ¬ Covered d v) :
    Covered (disclose d s) v ↔ s.1 = v.1 ∧ ∀ j ∈ missing d v, s.2 j = v.2 j := by
  constructor
  · intro hc
    have hi : v.1 = s.1 := by
      by_contra hn
      exact h (by simpa [Covered, disclose, hn] using hc)
    refine ⟨hi.symm, ?_⟩
    intro j hj
    have hj' : v.2 j ∉ d v.1 j := (Finset.mem_filter.mp hj).2
    have hh := hc j
    unfold disclose at hh
    rw [ite_eq_left hi, Finset.mem_insert] at hh
    exact (hh.resolve_right hj').symm
  · rintro ⟨hi, hl⟩ j
    by_cases hj : v.2 j ∈ d v.1 j
    · simp [disclose, hi, hj]
    · have he := hl j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
      simp [disclose, hi, he]

/-- Disclosing another signature preserves each covered candidate. -/
theorem covered_disclose {d : Disclosures} {v : View} (s : View) (h : Covered d v) :
    Covered (disclose d s) v := by
  intro j
  unfold disclose
  split_ifs
  · exact Finset.mem_insert_of_mem (h j)
  · exact h j

/-- Replaying an already disclosed digest adds no new leaves. -/
theorem disclose_replay {d : Disclosures} {s : View} (h : Covered d s) : disclose d s = d := by
  funext i j
  by_cases hi : i = s.1
  · subst i
    simp [disclose, h j]
  · simp [disclose, hi]

variable {Y : Type}

/-- Raw signer answers that match the candidate's instance and all its missing leaf positions.
The byte encoding retains all nine unparsed bits. -/
noncomputable def completions (enc : Y ≃ HashOutput) (d : Disclosures) (v : View) : Finset Y :=
  let leaves := Fintype.piFinset fun j => if j ∈ missing d v then {v.2 j} else Finset.univ
  let views := ({v.1} : Finset Instance) ×ˢ leaves
  (views ×ˢ (Finset.univ : Finset (BitVec 2 × BitVec 7))).map
    ((enc.trans (Equiv.ofBijective MessageDigest.split
      MessageDigest.split_bijective)).symm.toEmbedding)

theorem mem_completions (enc : Y ≃ HashOutput) (d : Disclosures) (v : View)
    (h : ¬ Covered d v) (y : Y) :
    y ∈ completions enc d v ↔ Covered (disclose d (MessageDigest.parse (enc y))) v := by
  rw [completion_iff h]
  simp only [completions, Finset.mem_map_equiv, Finset.mem_product, Finset.mem_univ,
    and_true, Finset.mem_singleton, Fintype.mem_piFinset]
  change (_ = _ ∧ ∀ j, (MessageDigest.parse (enc y)).2 j ∈
    (if j ∈ missing d v then {v.2 j} else Finset.univ)) ↔ _
  apply and_congr_right
  intro _
  constructor
  · intro h j hj
    simpa [hj] using h j
  · intro h j
    by_cases hj : j ∈ missing d v <;> simp [hj, h]

/-- Exact number of raw digests that complete a single uncovered candidate. -/
theorem card_completions (enc : Y ≃ HashOutput) (d : Disclosures) (v : View) :
    (completions enc d v).card = 512 * 4096 ^ (14 - (missing d v).card) := by
  simp only [completions, Finset.card_map, Finset.card_product, Finset.card_singleton, one_mul,
    Fintype.card_piFinset, Finset.card_univ, Fintype.card_prod, Fintype.card_bitVec]
  have h (j : Tree) : (if j ∈ missing d v then {v.2 j} else (Finset.univ : Finset Leaf)).card =
      if j ∈ (missing d v)ᶜ then 4096 else 1 := by
    by_cases hj : j ∈ missing d v <;> simp [hj, Leaf, forsHeight]
  simp_rw [h]
  rw [Fintype.prod_ite_mem, Finset.prod_const, Finset.card_compl]
  simp [ForsCoverage.Tree, forsTrees, Nat.mul_comm]

variable [Fintype Y] [DecidableEq Y] [Nonempty Y]

private theorem cell_mass (v : Option Y → ℂ) :
    ∑ u, ‖(cellCompress Y *ᵥ v) u‖ ^ 2 = ∑ u, ‖v u‖ ^ 2 := by
  have hc : ‖cellCompress Y‖ ≤ 1 := l2_opNorm_le_one_of_conjTranspose_mul_self
    (by rw [conjTranspose_cellCompress, cellCompress_mul_self])
  have le (w : Option Y → ℂ) : ∑ u, ‖(cellCompress Y *ᵥ w) u‖ ^ 2 ≤ ∑ u, ‖w u‖ ^ 2 := by
    apply (sum_norm_mulVec_sq_le _ _).trans
    exact mul_le_of_le_one_left (by positivity) (by nlinarith [norm_nonneg (cellCompress Y)])
  refine le_antisymm (le _) ?_
  simpa [mulVec_mulVec, cellCompress_mul_self] using le (cellCompress Y *ᵥ v)

/-- The cell vector remaining after a classical answer to the ordinary shared-table read.
The fallback specifies the value read in the empty sector of the uncompressed table. -/
noncomputable def readBranch (fallback y : Y) (v : Option Y → ℂ) : Option Y → ℂ :=
  cellCompress Y *ᵥ fun u => if u.getD fallback = y then (cellCompress Y *ᵥ v) u else 0

omit [Nonempty Y] in
/-- A selected answer's post-state gives precisely the ordinary compressed oracle's matrix
element. The joint amplitude includes recompression of the signer's cell. -/
theorem compressedOracle_readBranch {X : Type} [Fintype X] [DecidableEq X] [AddCommGroup Y]
    (a : X) (y : Y) (D D' : Database X Y) :
    compressedOracle X Y ((a, y), D') ((a, 0), D) =
      if D' = Function.update D a (D' a) then
        readBranch 0 y (Pi.single (D a) 1) (D' a) else 0 := by
  classical
  by_cases he : D' = Function.update D a (D' a)
  · rw [ite_eq_left he]
    have h := congrFun (compressedOracle_mulVec_single a (0 : Y) D) ((a, y), D')
    rw [mulVec_single_one, Matrix.col_apply] at h
    rw [h]
    have hu (u : Option Y) : Function.update D a u = D' ↔ u = D' a := by
      conv_lhs => rhs; rw [he]
      exact (Function.update_injective D a).eq_iff
    have hu' (u : Option Y) : D' = Function.update D a u ↔ D' a = u :=
      eq_comm.trans ((hu u).trans eq_comm)
    simp only [readBranch, Matrix.mulVec_single_one, Matrix.col_apply]
    change _ = ∑ u, cellCompress Y (D' a) u *
      (if u.getD 0 = y then cellCompress Y u (D a) else 0)
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, Prod.mk.injEq, true_and,
      zero_add, hu', smul_eq_mul, mul_ite, mul_one, mul_zero]
    apply Finset.sum_congr rfl
    intro u _
    by_cases hy : u.getD 0 = y
    · simp only [hy, true_and, ite_true, Finset.sum_ite_eq, Finset.mem_univ]
    · simp [Ne.symm hy, hy]
  · rw [ite_eq_right he]
    exact not_ne_iff.mp fun h => he (eq_update_of_compressedOracle_apply_ne_zero h)

/-- Squared post-read mass for an acceptance set disjoint in the classical answer. -/
noncomputable def readMass (fallback : Y) (s : Finset Y) (v : Option Y → ℂ) : ℝ :=
  ∑ y ∈ s, ∑ u, ‖readBranch fallback y v u‖ ^ 2

private theorem readMass_eq (fallback : Y) (s : Finset Y) (v : Option Y → ℂ) :
    readMass fallback s v =
      ∑ u, if u.getD fallback ∈ s then ‖(cellCompress Y *ᵥ v) u‖ ^ 2 else 0 := by
  unfold readMass readBranch
  simp_rw [cell_mass]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  by_cases h : u.getD fallback ∈ s <;> simp [apply_ite, eq_comm, h]

/-- Repeating the same honest read fixes its previous branch and annihilates every other
answer, including when the pre-read cell was entangled with an external register. -/
theorem readBranch_repeat (fallback y z : Y) (v : Option Y → ℂ) :
    readBranch fallback z (readBranch fallback y v) =
      if y = z then readBranch fallback y v else 0 := by
  unfold readBranch
  simp only [mulVec_mulVec, cellCompress_mul_self, one_mulVec]
  by_cases h : y = z
  · subst z
    rw [ite_eq_left rfl]
    apply congrArg (cellCompress Y *ᵥ ·)
    funext u
    by_cases h : u.getD fallback = y <;> simp [h]
  · rw [ite_eq_right h]
    have hz : (fun u : Option Y => if u.getD fallback = z then
        (if u.getD fallback = y then (cellCompress Y *ᵥ v) u else 0) else 0) = 0 := by
      funext u
      split_ifs <;> simp_all
    rw [hz, mulVec_zero]

/-- The entire honest signing read preserves the incoming probability mass. -/
theorem readMass_univ (fallback : Y) (v : Option Y → ℂ) :
    readMass fallback Finset.univ v = ∑ u, ‖v u‖ ^ 2 := by
  simpa only [readMass_eq, Finset.mem_univ, ite_true] using cell_mass v

/-- Exact charge on an entirely empty signing cell, for any accepted set of raw digests. -/
theorem readMass_empty (fallback : Y) (s : Finset Y) (z : ℂ) :
    readMass fallback s (Pi.single none z) =
      (s.card : ℝ) / Fintype.card Y * ‖z‖ ^ 2 := by
  have hN : ‖cellAmp Y‖ ^ 2 = (Fintype.card Y : ℝ)⁻¹ := by
    rw [sq, ← norm_mul, cellAmp_mul_self, norm_inv, Complex.norm_natCast]
  rw [readMass_eq, Fintype.sum_option]
  simp [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_pow, hN, div_eq_mul_inv, mul_assoc]

/-- The answer is uniform on the empty-cell part of the incoming vector. The entire filled
part, including its coherence with the empty part, is charged explicitly. -/
theorem readMass_le (fallback : Y) (s : Finset Y) (v : Option Y → ℂ) :
    readMass fallback s v ≤ 2 * ((s.card : ℝ) / Fintype.card Y * ‖v none‖ ^ 2 +
      ∑ y : Y, ‖v (some y)‖ ^ 2) := by
  classical
  let a : Option Y → ℂ := Pi.single none (v none)
  let b : Option Y → ℂ := fun u => u.elim 0 (fun y => v (some y))
  have hab : v = a + b := by ext i; cases i <;> simp [a, b]
  have ha := readMass_empty fallback s (v none)
  change readMass fallback s a = _ at ha
  have hb : readMass fallback s b ≤ ∑ y : Y, ‖v (some y)‖ ^ 2 := by
    rw [readMass_eq]
    calc
      _ ≤ ∑ u, ‖(cellCompress Y *ᵥ b) u‖ ^ 2 := by
        apply Finset.sum_le_sum; intro i _; split_ifs <;> first | exact le_rfl | positivity
      _ = _ := by rw [cell_mass, Fintype.sum_option]; simp [b]
  calc
    _ ≤ 2 * (readMass fallback s a + readMass fallback s b) := by
      simp only [readMass_eq, ← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro u _
      split_ifs
      · rw [hab, mulVec_add, Pi.add_apply]
        have hnorm := norm_add_le ((cellCompress Y *ᵥ a) u) ((cellCompress Y *ᵥ b) u)
        nlinarith [sq_nonneg (‖(cellCompress Y *ᵥ a) u‖ - ‖(cellCompress Y *ᵥ b) u‖),
          pow_le_pow_left₀ (norm_nonneg _) hnorm 2]
      · norm_num
    _ ≤ _ := by rw [ha]; linarith

variable {X E R : Type} [Fintype X] [DecidableEq X] [Fintype E] [Fintype R]

/-- All database cells apart from the classical signing address. -/
abbrev Rest (a : X) := {i : X // i ≠ a} → Option Y

/-- Incoming amplitudes for one fixed private-workspace coordinate and one assignment of
every cell except the signer's. No measurement is performed in this decomposition. -/
def fibre (ψ : E → Database X Y → ℂ) (e : E) (a : X) (t : Rest (Y := Y) a) : Option Y → ℂ :=
  fun u => ψ e ((Equiv.funSplitAt a (Option Y)).symm (u, t))

/-- The previously recorded, still-fresh candidates. The type of the remaining database
excludes the address of the current signing call. The ledger excludes older signer addresses. -/
noncomputable def candidates (enc : Y ≃ HashOutput) (d : Disclosures) (signed : Finset X)
    (a : X) (t : Rest (Y := Y) a) : Finset View := by
  classical
  exact Finset.univ.biUnion fun i : {i : X // i ≠ a} =>
    match t i with
    | none => ∅
    | some y => if i.val ∈ signed ∨ Covered d (MessageDigest.parse (enc y)) then ∅
      else {MessageDigest.parse (enc y)}

/-- The signer answers for which at least one prior fresh candidate becomes newly covered. -/
noncomputable def activating (enc : Y ≃ HashOutput) (d : Disclosures) (signed : Finset X)
    (a : X) (t : Rest (Y := Y) a) : Finset Y :=
  (candidates enc d signed a t).biUnion (completions enc d)

omit [Fintype Y] [Nonempty Y] in
/-- Membership is witnessed by a fresh address other than the signer's, a filled prior
cell there, and a digest whose coverage changes under the honest signer answer. -/
theorem mem_activating (enc : Y ≃ HashOutput) (d : Disclosures) (signed : Finset X)
    (a : X) (t : Rest (Y := Y) a) (y : Y) :
    y ∈ activating enc d signed a t ↔ ∃ (i : {i : X // i ≠ a}) (z : Y),
      i.val ∉ signed ∧ t i = some z ∧ ¬ Covered d (MessageDigest.parse (enc z)) ∧
        Covered (disclose d (MessageDigest.parse (enc y))) (MessageDigest.parse (enc z)) := by
  classical
  unfold activating candidates
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨v, ⟨i, hv⟩, hy⟩
    cases hz : t i with
    | none => simp [hz] at hv
    | some z =>
      simp only [hz] at hv
      split_ifs at hv with hh
      · simp at hv
      · obtain rfl := Finset.mem_singleton.mp hv
        exact ⟨i, z, fun h => hh (.inl h), hz, fun h => hh (.inr h),
          (mem_completions _ _ _ (fun h => hh (.inr h)) _).mp hy⟩
  · rintro ⟨i, z, hi, hz, hu, hc⟩
    refine ⟨_, ⟨i, ?_⟩, (mem_completions _ _ _ hu _).mpr hc⟩
    simp [hz, hi, hu]

/-- Coverage on the retained cells of one database fibre, excluding earlier signers' addresses.
The index type already excludes the current signer. -/
def recordedCovered (enc : Y ≃ HashOutput) (d : Disclosures) (signed : Finset X)
    (a : X) (t : Rest (Y := Y) a) : Prop :=
  ∃ (i : {i : X // i ≠ a}) (z : Y), i.val ∉ signed ∧ t i = some z ∧
    Covered d (MessageDigest.parse (enc z))

instance (enc : Y ≃ HashOutput) (d : Disclosures) (signed : Finset X)
    (a : X) (t : Rest (Y := Y) a) : Decidable (recordedCovered enc d signed a t) :=
  inferInstanceAs (Decidable (∃ (i : {i : X // i ≠ a}) (z : Y),
    i.val ∉ signed ∧ t i = some z ∧ Covered d (MessageDigest.parse (enc z))))

/-- The complete post-signing coverage event. The ledger update uses the actual table answer. -/
noncomputable def postAnswers (enc : Y ≃ HashOutput) (d : Disclosures) (signed : Finset X)
    (a : X) (t : Rest (Y := Y) a) : Finset Y := by
  classical
  exact Finset.univ.filter fun y => recordedCovered enc
    (disclose d (MessageDigest.parse (enc y))) signed a t

/-- Existing covered mass is retained exactly on each surviving fibre. On all other fibres
the post-read event consists exactly of the new activating answers. -/
theorem readMass_post (fallback : Y) (enc : Y ≃ HashOutput) (d : Disclosures) (signed : Finset X)
    (a : X) (t : Rest (Y := Y) a) (v : Option Y → ℂ) :
    readMass fallback (postAnswers enc d signed a t) v =
      (if recordedCovered enc d signed a t then ∑ u, ‖v u‖ ^ 2 else
        readMass fallback (activating enc d signed a t) v) := by
  classical
  by_cases h : recordedCovered enc d signed a t
  · rw [ite_eq_left h]
    have hall : postAnswers enc d signed a t = Finset.univ := by
      ext y
      obtain ⟨i, z, hi, hz, hc⟩ := h
      simp only [postAnswers, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact ⟨i, z, hi, hz, covered_disclose _ hc⟩
    rw [hall, readMass_univ]
  · rw [ite_eq_right h]
    apply congrArg (fun s => readMass fallback s v)
    apply Finset.ext
    intro y
    have hm : y ∈ postAnswers enc d signed a t ↔
        recordedCovered enc (disclose d (MessageDigest.parse (enc y))) signed a t := by
      unfold postAnswers
      exact ⟨fun hy => (Finset.mem_filter.mp hy).2, fun hy =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩
    rw [hm, mem_activating]
    unfold recordedCovered
    constructor
    · rintro ⟨i, z, hi, hz, hc⟩
      exact ⟨i, z, hi, hz, fun hu => h ⟨i, z, hi, hz, hu⟩, hc⟩
    · rintro ⟨i, z, hi, hz, _, hc⟩
      exact ⟨i, z, hi, hz, hc⟩

omit [Fintype Y] [Nonempty Y] in
/-- Replaying a recorded answer whose view is already disclosed activates no candidates. -/
theorem replay_not_activating (enc : Y ≃ HashOutput) (d : Disclosures) (signed : Finset X)
    (a : X) (t : Rest (Y := Y) a) (y : Y) (hc : Covered d (MessageDigest.parse (enc y))) :
    y ∉ activating enc d signed a t := by
  rintro h
  obtain ⟨_, _, _, _, hu, hv⟩ := (mem_activating ..).mp h
  exact hu (disclose_replay hc ▸ hv)

omit [Fintype Y] [Nonempty Y] in
/-- Union bound using the complete missing-position profile of the prior candidates. -/
theorem card_activating_le (enc : Y ≃ HashOutput) (d : Disclosures) (signed : Finset X)
    (a : X) (t : Rest (Y := Y) a) :
    (activating enc d signed a t).card ≤
      ∑ v ∈ candidates enc d signed a t, 512 * 4096 ^ (14 - (missing d v).card) := by
  classical
  exact (Finset.card_biUnion_le).trans_eq (Finset.sum_congr rfl fun v _ => card_completions enc d v)

omit [Nonempty Y] in
/-- A quantitative cap on the empty-cell term at a specified missing-leaf threshold. -/
theorem density_le_of_missing (enc : Y ≃ HashOutput) (d : Disclosures) (signed : Finset X)
    (a : X) (t : Rest (Y := Y) a) {q m : ℕ} (hq : (candidates enc d signed a t).card ≤ q)
    (hm : ∀ v ∈ candidates enc d signed a t, m ≤ (missing d v).card) :
    ((activating enc d signed a t).card : ℝ) / Fintype.card Y ≤
      q * (512 * 4096 ^ (14 - m)) / (2 ^ 240 : ℝ) := by
  have hy : Fintype.card Y = 2 ^ 240 := (Fintype.card_congr enc).trans (Fintype.card_bitVec _)
  have hnat : (activating enc d signed a t).card ≤ q * (512 * 4096 ^ (14 - m)) := by
    apply (card_activating_le ..).trans
    calc
      _ ≤ ∑ _v ∈ candidates enc d signed a t, 512 * 4096 ^ (14 - m) := by
        apply Finset.sum_le_sum
        intro v hv
        exact Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left (hm v hv) _))
      _ ≤ _ := by simpa using Nat.mul_le_mul_right (512 * 4096 ^ (14 - m)) hq
  rw [hy]
  push_cast
  gcongr <;> first | exact_mod_cast hnat | norm_num

omit [DecidableEq Y] [Nonempty Y] [Fintype E] in
/-- Reindexing the unchanged database cells shows exactly how much filled-cell mass a uniformly
chosen signing address encounters in an arbitrary prior state. -/
theorem sum_filled (ψ : E → Database X Y → ℂ) (e : E) (addr : R → X) :
    ∑ r, ∑ t : Rest (Y := Y) (addr r), ∑ y : Y, ‖fibre ψ e (addr r) t (some y)‖ ^ 2 =
      ∑ D : Database X Y, ((Finset.univ.filter fun r => (D (addr r)).isSome).card : ℝ) *
        ‖ψ e D‖ ^ 2 := by
  classical
  have hr (r : R) : ∑ t : Rest (Y := Y) (addr r), ∑ y : Y, ‖fibre ψ e (addr r) t (some y)‖ ^ 2 =
      ∑ D : Database X Y, if (D (addr r)).isSome then ‖ψ e D‖ ^ 2 else 0 := by
    let eqv := Equiv.funSplitAt (addr r) (Option Y)
    rw [← eqv.symm.sum_comp, Fintype.sum_prod_type_right]
    apply Finset.sum_congr rfl
    intro t _
    have hu (u : Option Y) : eqv.symm (u, t) (addr r) = u :=
      congrArg Prod.fst (eqv.apply_symm_apply (u, t))
    simp only [Fintype.sum_option, hu, Option.isSome_none, Option.isSome_some, Bool.false_eq_true,
      ite_false, ite_true, zero_add]
    rfl
  simp_rw [hr]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro D _
  simp

/-- Probability mass transferred to newly covered candidates by an honest read at a freshly
uniform randomizer. The pre-call state is shared by all randomizer choices. -/
noncomputable def activationMass (fallback : Y) (enc : Y ≃ HashOutput)
    (ledger : E → Disclosures) (signed : E → Finset X) (addr : E → R → X)
    (ψ : E → Database X Y → ℂ) : ℝ :=
  (∑ e, ∑ r, ∑ t : Rest (Y := Y) (addr e r),
    readMass fallback (activating enc (ledger e) (signed e) (addr e r) t) (fibre ψ e (addr e r) t))
      / Fintype.card R

/-- One honest signing step with a fresh randomizer. The first charge is the actual
completion density on empty-cell fibres. The second is the prior mass on the signing-address
family, with multiplicity visible even for an encoding with collisions. -/
theorem activationMass_le (fallback : Y) (enc : Y ≃ HashOutput) (ledger : E → Disclosures)
    (signed : E → Finset X) (addr : E → R → X) (ψ : E → Database X Y → ℂ) :
    activationMass fallback enc ledger signed addr ψ ≤
      (2 * ∑ e, ((∑ r, ∑ t : Rest (Y := Y) (addr e r),
        ((activating enc (ledger e) (signed e) (addr e r) t).card : ℝ) / Fintype.card Y *
          ‖fibre ψ e (addr e r) t none‖ ^ 2) +
        ∑ D : Database X Y, ((Finset.univ.filter fun r => (D (addr e r)).isSome).card : ℝ) *
          ‖ψ e D‖ ^ 2)) / Fintype.card R := by
  unfold activationMass
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  rw [← sum_filled ψ e (addr e), ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro r _
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun t _ => readMass_le _ _ _

omit [Nonempty Y] [DecidableEq Y] [Fintype E] in
private theorem empty_le (ψ : E → Database X Y → ℂ) (e : E) (a : X) :
    ∑ t, ‖fibre ψ e a t none‖ ^ 2 ≤ ∑ D, ‖ψ e D‖ ^ 2 := by
  rw [← (Equiv.funSplitAt a (Option Y)).symm.sum_comp, Fintype.sum_prod_type_right]
  apply Finset.sum_le_sum
  intro t _
  exact Finset.single_le_sum (f := fun u => ‖fibre ψ e a t u‖ ^ 2)
    (fun k _ => sq_nonneg _) (Finset.mem_univ none)

/-- If the incoming state has mass at most one, the signing charge is bounded by twice the
empty-cell completion density plus twice the expected fraction of occupied randomizers.
Only database configurations with nonzero amplitude require caps. -/
theorem activationMass_le_caps [Nonempty R] (fallback : Y) (enc : Y ≃ HashOutput)
    (ledger : E → Disclosures) (signed : E → Finset X) (addr : E → R → X)
    (ψ : E → Database X Y → ℂ) (δ : ℝ) (hδ : 0 ≤ δ) (k : ℕ)
    (hstate : (∑ e, ∑ D, ‖ψ e D‖ ^ 2) ≤ 1)
    (hc : ∀ e r t, fibre ψ e (addr e r) t none ≠ 0 →
      ((activating enc (ledger e) (signed e) (addr e r) t).card : ℝ) / Fintype.card Y ≤ δ)
    (hk : ∀ e D, ψ e D ≠ 0 →
      (Finset.univ.filter fun r => (D (addr e r)).isSome).card ≤ k) :
    activationMass fallback enc ledger signed addr ψ ≤ 2 * (δ + k / (Fintype.card R : ℝ)) := by
  apply (activationMass_le ..).trans
  have hr : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos
  apply (div_le_iff₀ hr).mpr
  calc
    _ ≤ 2 * ∑ e, ((Fintype.card R : ℝ) * δ + k) * (∑ D, ‖ψ e D‖ ^ 2) := by
      gcongr with e
      rw [add_mul]
      apply add_le_add
      · calc
          _ ≤ ∑ _r : R, δ * (∑ D, ‖ψ e D‖ ^ 2) := by
            apply Finset.sum_le_sum
            intro r _
            apply le_trans _ (mul_le_mul_of_nonneg_left (empty_le ψ e (addr e r)) hδ)
            rw [Finset.mul_sum]
            apply Finset.sum_le_sum
            intro t _
            by_cases h : fibre ψ e (addr e r) t none = 0
            · simp [h]
            · exact mul_le_mul_of_nonneg_right (hc e r t h) (sq_nonneg _)
          _ = _ := by simp [mul_assoc]
      · rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro D _
        by_cases h : ψ e D = 0
        · simp [h]
        · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk e D h) (sq_nonneg _)
    _ ≤ 2 * (((Fintype.card R : ℝ) * δ + k) * 1) := by
      rw [← Finset.mul_sum]
      gcongr
    _ = _ := by field_simp

/-- The memo table is keyed by framed messages. A new message uses the fresh uniform draw
and inserts it. On a repeat, the existing randomizer is returned. -/
def chooseRandomizer {M : Type} [DecidableEq M] (table : M → Option R) (m : M) (draw : R) :
    R × (M → Option R) :=
  let r := (table m).getD draw
  (r, Function.update table m (some r))

omit [Fintype R] in
/-- Reusing a framed message leaves the memo table unchanged. -/
theorem chooseRandomizer_hit {M : Type} [DecidableEq M] (table : M → Option R) (m : M)
    (draw r : R) (h : table m = some r) : chooseRandomizer table m draw = (r, table) := by
  unfold chooseRandomizer
  simp only [h, Option.getD_some]
  rw [← h, Function.update_eq_self]

omit [Fintype R] in
/-- The first use of a frame stores exactly the fresh draw. -/
theorem chooseRandomizer_miss {M : Type} [DecidableEq M] (table : M → Option R) (m : M)
    (draw : R) (h : table m = none) :
    chooseRandomizer table m draw = (draw, Function.update table m (some draw)) := by
  simp [chooseRandomizer, h]

/-- Probability of new coverage on one memoized signing call. The digest is always read
honestly from the prior state at the chosen raw address. -/
noncomputable def memoizedActivation {M : Type} [DecidableEq M] (fallback : Y)
    (enc : Y ≃ HashOutput) (d : E → Disclosures) (signed : E → Finset X)
    (memo : E → M → Option R) (frame : E → M) (addr : E → R → X)
    (ψ : E → Database X Y → ℂ) : ℝ :=
  activationMass fallback enc d signed
    (fun e draw => addr e (chooseRandomizer (memo e) (frame e) draw).1) ψ

/-- On a fresh framed message the memoized honest signing transition has the joint-state
bound, including the weight of previous queries at its raw digest addresses. -/
theorem memoizedActivation_le_of_fresh {M : Type} [DecidableEq M] [Nonempty R] (fallback : Y)
    (enc : Y ≃ HashOutput) (d : E → Disclosures) (signed : E → Finset X)
    (memo : E → M → Option R) (frame : E → M) (addr : E → R → X)
    (ψ : E → Database X Y → ℂ) (fresh : ∀ e, memo e (frame e) = none)
    (δ : ℝ) (hδ : 0 ≤ δ) (k : ℕ) (hstate : (∑ e, ∑ D, ‖ψ e D‖ ^ 2) ≤ 1)
    (hc : ∀ e r t, fibre ψ e (addr e r) t none ≠ 0 →
      ((activating enc (d e) (signed e) (addr e r) t).card : ℝ) / Fintype.card Y ≤ δ)
    (hk : ∀ e D, ψ e D ≠ 0 →
      (Finset.univ.filter fun r => (D (addr e r)).isSome).card ≤ k) :
    memoizedActivation fallback enc d signed memo frame addr ψ ≤
      2 * (δ + k / (Fintype.card R : ℝ)) := by
  simpa only [memoizedActivation, chooseRandomizer, fresh, Option.getD_none] using
    activationMass_le_caps fallback enc d signed addr ψ δ hδ k hstate hc hk

/-- The sum of the one-step charges at the stated budgets when each nonzero empty-cell fibre
has at most `2^48` candidates, each still missing five leaves, and at most `2^48` randomizers
hit an occupied cell. These profile and occupancy caps are hypotheses on the incoming state. -/
theorem five_missing_charge_at_cap :
    (2 ^ 64 : ℝ) * (2 * (2 ^ 48 * (512 * 4096 ^ (14 - 5 : ℕ)) / 2 ^ 240 +
      2 ^ 48 / 2 ^ 128)) = 33 / 32768 := by norm_num

/-- At four missing positions the same budget-only calculation exceeds one. -/
theorem four_missing_charge_at_cap :
    1 < (2 ^ 64 : ℝ) * (2 * (2 ^ 48 * (512 * 4096 ^ (14 - 4 : ℕ)) / 2 ^ 240 +
      2 ^ 48 / 2 ^ 128)) := by norm_num

/-- At a fixed public key the raw digest address determines both the memoized randomizer
and the framed message, even in a finite byte window containing these addresses. -/
theorem raw_family_injective {X M : Type} (bytes : X → Bytes) (pk : PublicKey)
    (frame : M → Bytes) (hf : Function.Injective frame) (addr : Digest × M → X)
    (h : ∀ r m, bytes (addr (r, m)) = Hashing.messageInput r pk (frame m)) :
    Function.Injective addr := by
  rintro ⟨r, m⟩ ⟨s, n⟩ he
  have he' := congrArg bytes he
  rw [h, h] at he'
  obtain ⟨hr, _, hm⟩ := Hashing.messageInput_injective he'
  exact Prod.ext hr (hf hm)

end SLHDSA.SHAKE128s.AdaptiveFors
