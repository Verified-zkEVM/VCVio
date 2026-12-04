/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Scores.Adaptive
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Scores.Adaptive

/-!
# A one-leaf deficit after one prior disclosure

A single disclosed view can have 4095 distinct uncovered neighbours at the same instance and
tree. The example is a conditional configuration of candidate digests, with no assertion about
the probability that a query-bounded program reaches it.
-/

public section

namespace SLHDSA.SHAKE128s.AdaptiveFors

open ForsCoverage

/-- The prior signing ledger contains one disclosed digest. -/
def singleView (v : View) : Disclosures := disclose (fun _ _ => ∅) v

/-- The candidate agrees with the disclosed digest everywhere except possibly in tree `j`. -/
def neighbour (v : View) (j : ForsCoverage.Tree) (l : Leaf) : View :=
  (v.1, Function.update v.2 j l)

private theorem missing_neighbour (v : View) (j : ForsCoverage.Tree) {l : Leaf} (h : l ≠ v.2 j) :
    missing (singleView v) (neighbour v j l) = {j} := by
  ext k
  by_cases hk : k = j
  · subst k
    simp [neighbour, missing, singleView, disclose, h]
  · simp [neighbour, missing, singleView, disclose, hk]

private theorem neighbour_uncovered (v : View) (j : ForsCoverage.Tree) {l : Leaf} (h : l ≠ v.2 j) :
    ¬ Covered (singleView v) (neighbour v j l) := by
  intro hc
  exact h (by simpa [singleView, neighbour, disclose] using hc j)

/-- Characterization of the signer answers completing any of the 4095 one-leaf neighbours. -/
theorem completes_neighbour_iff (v s : View) (j : ForsCoverage.Tree) :
    (∃ l : Leaf, l ≠ v.2 j ∧ Covered (disclose (singleView v) s) (neighbour v j l)) ↔
      s.1 = v.1 ∧ s.2 j ≠ v.2 j := by
  constructor
  · rintro ⟨l, hl, hc⟩
    obtain ⟨hi, hm⟩ := (completion_iff (neighbour_uncovered v j hl)).mp hc
    have he := hm j (by simp [missing_neighbour v j hl])
    exact ⟨hi, (by simpa [neighbour] using he : s.2 j = l) ▸ hl⟩
  · rintro ⟨hi, hj⟩
    refine ⟨s.2 j, hj, (completion_iff (neighbour_uncovered v j hj)).mpr ⟨hi, ?_⟩⟩
    intro k hk
    obtain rfl : k = j := by simpa [missing_neighbour v j hj] using hk
    simp [neighbour]

/-- Full raw answers accepting this family of neighbours. -/
noncomputable def neighbourAnswers (v : View) (j : ForsCoverage.Tree) : Finset HashOutput :=
  let leaves := Fintype.piFinset fun t => if t = j then Finset.univ.erase (v.2 j) else Finset.univ
  ((({v.1} : Finset Instance) ×ˢ leaves) ×ˢ
    (Finset.univ : Finset (BitVec 2 × BitVec 7))).map
      (Equiv.ofBijective MessageDigest.split MessageDigest.split_bijective).symm.toEmbedding

theorem mem_neighbourAnswers (v : View) (j : ForsCoverage.Tree) (y : HashOutput) :
    y ∈ neighbourAnswers v j ↔ ∃ l : Leaf, l ≠ v.2 j ∧
      Covered (disclose (singleView v) (MessageDigest.parse y)) (neighbour v j l) := by
  rw [completes_neighbour_iff]
  simp only [neighbourAnswers, Finset.mem_map_equiv, Finset.mem_product, Finset.mem_univ, and_true,
    Finset.mem_singleton, Fintype.mem_piFinset]
  change (_ ∧ ∀ t, (MessageDigest.parse y).2 t ∈ _) ↔ _
  apply and_congr_right
  intro _
  constructor
  · intro h
    simpa [eq_comm] using h j
  · intro h t
    by_cases he : t = j
    · subst t
      simpa [eq_comm] using h
    · simp [he]

theorem card_neighbourAnswers (v : View) (j : ForsCoverage.Tree) :
    (neighbourAnswers v j).card = 512 * 4095 * 4096 ^ 13 := by
  simp only [neighbourAnswers, Finset.card_map, Finset.card_product, Finset.card_singleton, one_mul,
    Finset.card_univ, Fintype.card_piFinset, Fintype.card_prod, Fintype.card_bitVec]
  have h (t : ForsCoverage.Tree) :
      (if t = j then Finset.univ.erase (v.2 j) else (Finset.univ : Finset Leaf)).card =
        if t = j then 4095 else 4096 := by
    by_cases he : t = j <;> simp [he, Leaf, forsHeight]
  simp_rw [h]
  rw [Finset.prod_ite]
  have heq : (Finset.univ.filter fun t : ForsCoverage.Tree => t = j) = {j} := by ext; simp
  have hne : (Finset.univ.filter fun t : ForsCoverage.Tree => t ≠ j) = ({j} : Finset _)ᶜ := by
    ext; simp
  rw [heq, hne]
  simp only [Finset.prod_const, Finset.card_compl, Finset.card_singleton]
  norm_num [ForsCoverage.Tree, forsTrees]

/-- One full raw digest for a prescribed view, with zero padding bits. -/
noncomputable def rawView (v : View) : HashOutput :=
  (Equiv.ofBijective MessageDigest.split MessageDigest.split_bijective).symm (v, 0, 0)

private theorem parse_rawView (v : View) : MessageDigest.parse (rawView v) = v :=
  congrArg Prod.fst (Equiv.apply_symm_apply
    (Equiv.ofBijective MessageDigest.split MessageDigest.split_bijective) (v, 0, 0))

/-- The example uses one cell per alternative leaf. The current signer is at `none` and
the previously signed address is `some (v.2 j)`. -/
noncomputable def neighbourRest (v : View) (j : ForsCoverage.Tree) :
    Rest (Y := HashOutput) (none : Option Leaf) := fun x =>
  x.val.map fun l => rawView (neighbour v j l)

/-- In this concrete fibre of the compressed database the exact activation set is the
full-answer set above. Both signer addresses are excluded. -/
theorem activating_neighbours (v : View) (j : ForsCoverage.Tree) :
    activating (Equiv.refl HashOutput) (singleView v) {some (v.2 j)} none (neighbourRest v j) =
      neighbourAnswers v j := by
  apply Finset.ext
  intro y
  rw [mem_activating, mem_neighbourAnswers]
  constructor
  · rintro ⟨⟨x, hx⟩, z, hi, hz, _, hc⟩
    cases x with
    | none => exact (hx rfl).elim
    | some l =>
      obtain rfl : rawView (neighbour v j l) = z := by simpa [neighbourRest] using hz
      exact ⟨l, by simpa using hi, by simpa [parse_rawView] using hc⟩
  · rintro ⟨l, hl, hc⟩
    refine ⟨⟨some l, by simp⟩, rawView (neighbour v j l), by simpa using hl, rfl, ?_, ?_⟩
    · simpa [parse_rawView] using neighbour_uncovered v j hl
    · simpa [parse_rawView] using hc

/-- On an empty signer cell, adding the worst-case conditional probability once per signing
request already exceeds one at the cap. -/
theorem neighbour_charge_at_cap (v : View) (j : ForsCoverage.Tree) :
    1 < (2 ^ 64 : ℝ) * readMass (0 : HashOutput) (activating (Equiv.refl HashOutput)
      (singleView v) {some (v.2 j)} none (neighbourRest v j)) (Pi.single none 1) := by
  rw [activating_neighbours, readMass_empty, card_neighbourAnswers]
  norm_num [HashOutput, messageDigestBytes, Fintype.card_bitVec]

end SLHDSA.SHAKE128s.AdaptiveFors
