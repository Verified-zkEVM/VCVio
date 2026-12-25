/-
Copyright (c) 2026 Quang Dao, Shared Merkle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Shared Merkle contributors
-/

module

public import VCVio.Quantum.VC.Merkle.Shared.Commutation
public import VCVio.Quantum.VC.Proof.OnlineSecurity

/-!
# The shared recording swap

Exchange the unsplit cell and the cell selected by extraction at every occupied tuple key.
The permutation fixes the empty register and preserves the number of occupied keys.
This is the shared-oracle version of the recording argument in `Quantum.VC.Proof.Online`.
-/

public section

open Matrix
open scoped Kronecker ENNReal ComplexOrder Matrix.Norms.L2Operator

namespace Quantum

namespace SharedRecReg

variable {k : ℕ} {Cm Cell : Type*} {Dm : Fin k → Type*}

section population

variable [Fintype Cm] [∀ i, Fintype (Dm i)]

/-- The occupied keys, including both the unsplit cell and every split cell at that key. -/
@[expose]
noncomputable def occupied (bot : Cell) (R : SharedRecReg k Cm Dm Cell)
  : Finset (SharedTpIC k Cm) :=
  open Classical in
  Finset.univ.filter fun q ↦ R.1 q ≠ bot ∨ ∃ t, R.2 ⟨q, t⟩ ≠ bot

/-- Membership in the occupied-key set. -/
@[simp]
theorem mem_occupied (bot : Cell) (R : SharedRecReg k Cm Dm Cell) (q : SharedTpIC k Cm) :
    q ∈ occupied bot R ↔ R.1 q ≠ bot ∨ ∃ t, R.2 ⟨q, t⟩ ≠ bot := by
  classical
  simp [occupied]

/-- The number of occupied keys of a recording register. -/
@[expose]
noncomputable def population (bot : Cell) (R : SharedRecReg k Cm Dm Cell) : ℕ :=
  (occupied bot R).card

/-- An empty record has no occupied keys, also when the key type is empty. -/
@[simp]
theorem occupied_const (bot : Cell) :
    occupied bot (const bot : SharedRecReg k Cm Dm Cell) = ∅ := by
  classical
  simp [occupied, const]

/-- An empty record has zero population. -/
@[simp]
theorem population_const (bot : Cell) :
    population bot (const bot : SharedRecReg k Cm Dm Cell) = 0 := by
  simp [population]

/-- Changing only cells at one key increases the recording population by at most one. -/
theorem population_le_of_eq_off_key (bot : Cell) (R R' : SharedRecReg k Cm Dm Cell)
    (q : SharedTpIC k Cm) (h₁ : ∀ p, p ≠ q → R'.1 p = R.1 p)
    (h₂ : ∀ p, p ≠ q → ∀ t, R'.2 ⟨p, t⟩ = R.2 ⟨p, t⟩) :
    population bot R' ≤ population bot R + 1 := by
  classical
  have hsub : occupied bot R' ⊆ insert q (occupied bot R) := by
    intro p hp
    by_cases hpq : p = q
    · simp [hpq]
    · rw [Finset.mem_insert]
      right
      simpa only [mem_occupied, h₁ p hpq, h₂ p hpq] using hp
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

end population

variable [∀ i, DecidableEq (Dm i)]
  {S : Type*} (ME : SharedMultiExtractor k Cm Dm S)

/-- Swap the unsplit cell at every key with the cell selected by extraction at that key. -/
@[expose]
def swap (s : S) (R : SharedRecReg k Cm Dm Cell) : SharedRecReg k Cm Dm Cell :=
  (fun q ↦ R.2 ⟨q, ME.extract q s⟩,
    fun qt ↦ if qt.2 = ME.extract qt.1 s then R.1 qt.1 else R.2 qt)

/-- Swapping twice restores all recording cells. -/
@[simp]
theorem swap_swap (s : S) (R : SharedRecReg k Cm Dm Cell) : swap ME s (swap ME s R) = R := by
  apply Prod.ext
  · funext q
    simp [swap]
  · funext qt
    rcases qt with ⟨q, t⟩
    by_cases ht : t = ME.extract q s
    · subst ht
      simp [swap]
    · simp [swap, ht]

/-- The recording swap as an involutive basis permutation. -/
@[expose]
def swapEquiv (s : S) : Equiv.Perm (SharedRecReg k Cm Dm Cell) where
  toFun := swap ME s
  invFun := swap ME s
  left_inv := swap_swap ME s
  right_inv := swap_swap ME s

/-- The swap fixes the all-bottom record for every private basis state. -/
@[simp]
theorem swap_const (s : S) (bot : Cell) :
    swap ME s (const bot : SharedRecReg k Cm Dm Cell) = const bot := by
  apply Prod.ext
  · rfl
  · funext qt
    simp [swap, const]

/-- Equality off the unsplit queried cell after swapping is equality off the selected split
cell before swapping. This identifies the spectator registers in recording conjugacy. -/
theorem swap_rest_eq_iff (s : S) (q : SharedTpIC k Cm) (R R' : SharedRecReg k Cm Dm Cell) :
    ((∀ p, p ≠ q → (swap ME s R).1 p = (swap ME s R').1 p) ∧
      (swap ME s R).2 = (swap ME s R').2) ↔
    (R.1 = R'.1 ∧ ∀ qt : SharedTpICD k Cm Dm,
      qt ≠ ⟨q, ME.extract q s⟩ → R.2 qt = R'.2 qt) := by
  exact cellSwap_rest (fun q ↦ ME.extract q s) q R R'

variable [Fintype Cm] [∀ i, Fintype (Dm i)]

/-- The swap preserves the occupied keys exactly. -/
@[simp]
theorem occupied_swap (s : S) (bot : Cell) (R : SharedRecReg k Cm Dm Cell) :
    occupied bot (swap ME s R) = occupied bot R := by
  classical
  have forward (R : SharedRecReg k Cm Dm Cell) :
      occupied bot (swap ME s R) ⊆ occupied bot R := by
    intro q hq
    rw [mem_occupied] at hq ⊢
    rcases hq with hq | ⟨t, ht⟩
    · exact Or.inr ⟨ME.extract q s, hq⟩
    · change (if t = ME.extract q s then R.1 q else R.2 ⟨q, t⟩) ≠ bot at ht
      split_ifs at ht
      · exact Or.inl ht
      · exact Or.inr ⟨t, ht⟩
  exact Finset.Subset.antisymm (forward R) (by simpa using forward (swap ME s R))

/-- The recording population is invariant under the swap. -/
@[simp]
theorem population_swap (s : S) (bot : Cell) (R : SharedRecReg k Cm Dm Cell) :
    population bot (swap ME s R) = population bot R := by
  simp [population]

/-- The swap acts identically on a record with no occupied keys. -/
theorem swap_eq_self_of_population_eq_zero (s : S) (bot : Cell)
    (R : SharedRecReg k Cm Dm Cell) (h : population bot R = 0) : swap ME s R = R := by
  have hR : R = const bot := by
    have he : occupied bot R = ∅ := Finset.card_eq_zero.mp h
    have hz (q : SharedTpIC k Cm) : R.1 q = bot ∧ ∀ t, R.2 ⟨q, t⟩ = bot := by
      have hn : q ∉ occupied bot R := by simp [he]
      simpa only [mem_occupied, not_or, not_not, not_exists] using hn
    exact Prod.ext (funext fun q ↦ (hz q).1) (funext fun qt ↦ (hz qt.1).2 qt.2)
  simp [hR]

/-- On a given recording basis state, the swap depends only on extractor outputs at occupied
keys. Thus an empty list of relevant outputs also gives an exact, constant action. -/
theorem swap_eq_of_extract_eq_on_occupied (s s' : S) (bot : Cell)
    (R : SharedRecReg k Cm Dm Cell)
    (h : ∀ q ∈ occupied bot R, ME.extract q s = ME.extract q s') :
    swap ME s R = swap ME s' R := by
  classical
  have hz (q : SharedTpIC k Cm) (hq : q ∉ occupied bot R) :
      R.1 q = bot ∧ ∀ t, R.2 ⟨q, t⟩ = bot := by
    simpa only [mem_occupied, not_or, not_not, not_exists] using hq
  apply Prod.ext
  · funext q
    by_cases hq : q ∈ occupied bot R
    · simp only [swap, h q hq]
    · exact ((hz q hq).2 _).trans ((hz q hq).2 _).symm
  · funext qt
    obtain ⟨q, t⟩ := qt
    by_cases hq : q ∈ occupied bot R
    · simp only [swap, h q hq]
    · simp [swap, (hz q hq).1, (hz q hq).2]

end SharedRecReg

namespace SharedOnline

section
variable {k : ℕ} {Cm Yr S Cell : Type*} {Dm : Fin k → Type*}
  [Fintype Cm] [DecidableEq Cm] [∀ i, Fintype (Dm i)] [∀ i, DecidableEq (Dm i)]
  [DecidableEq S] [DecidableEq Cell]
/-- The recording swap conjugates the two recording ports entrywise. -/
theorem recordUnitary_swap_apply (ME : SharedMultiExtractor k Cm Dm S)
    (U : Matrix (Yr × Cell) (Yr × Cell) ℂ)
    (q p : SharedTpIC k Cm) (y z : Yr) (s r : S) (R R' : SharedRecReg k Cm Dm Cell) :
    sharedRecordUnitary U ((q, y), (s, SharedRecReg.swap ME s R))
      ((p, z), (r, SharedRecReg.swap ME r R')) =
    sharedRecordMEUnitary ME U ((q, y), (s, R)) ((p, z), (r, R')) := by
  exact cellControlled_swap (fun s q ↦ ME.extract q s) U q p y z s r R R'
end

end SharedOnline

namespace SharedRecReg
variable {k : ℕ} {Cm Cell S : Type*} {Dm : Fin k → Type*}
  [∀ i, DecidableEq (Dm i)] (ME : SharedMultiExtractor k Cm Dm S)
/-- The extraction-controlled swap on the entire private register. -/
@[expose]
def privateSwapEquiv : Equiv.Perm (S × SharedRecReg k Cm Dm Cell) :=
  Equiv.prodCongrRight (swapEquiv ME)
/-- The private swap keeps the oracle basis state and swaps its recording cells. -/
@[simp]
theorem privateSwapEquiv_apply (s : S) (R : SharedRecReg k Cm Dm Cell) :
    privateSwapEquiv ME (s, R) = (s, swap ME s R) := rfl
/-- The private swap is its own inverse. -/
@[simp]
theorem privateSwapEquiv_symm : (privateSwapEquiv (Cell := Cell) ME).symm =
    privateSwapEquiv ME := rfl
variable [Fintype Cm] [∀ i, Fintype (Dm i)] [DecidableEq S] [DecidableEq Cell]
/-- The unitary basis matrix of the private recording swap (ePrint 2025/2166,
Definition 9.9, p. 66). -/
@[expose]
noncomputable def swapUnitary : Matrix (S × SharedRecReg k Cm Dm Cell)
    (S × SharedRecReg k Cm Dm Cell) ℂ := basisMatrix (privateSwapEquiv ME)
/-- The recording swap is unitary, with no hypothesis on the extractor. -/
theorem swapUnitary_mem_unitaryGroup [DecidableEq Cm] [Fintype S] [Fintype Cell] :
    swapUnitary (Cell := Cell) ME ∈ unitaryGroup _ ℂ :=
  basisMatrix_perm_mem_unitaryGroup _
/-- The recording swap is Hermitian. -/
@[simp]
theorem swapUnitary_conjTranspose : (swapUnitary (Cell := Cell) ME)ᴴ = swapUnitary ME := by
  rw [swapUnitary, conjTranspose_basisMatrix_equiv, privateSwapEquiv_symm]
/-- The swap fixes arbitrary oracle states tensored with the empty recording register. -/
theorem swapUnitary_initial [DecidableEq Cm] [Fintype S] [Fintype Cell]
    (σ : Matrix S S ℂ) (bot : Cell) :
    MatrixMap.conj (swapUnitary ME) (σ ⊗ₖ (SubState.basis (const bot)).matrix) =
      σ ⊗ₖ (SubState.basis (const bot)).matrix := by
  rw [swapUnitary, conj_basisMatrix_equiv, privateSwapEquiv_symm]
  ext ⟨s, R⟩ ⟨r, R'⟩
  have hs (s : S) (R : SharedRecReg k Cm Dm Cell) :
      const bot = swap ME s R ↔ const bot = R := by
    constructor
    · intro h
      have hh := congrArg (swap ME s) h
      simpa only [swap_swap, swap_const] using hh
    · rintro rfl
      exact (swap_const ME s bot).symm
  simp only [submatrix_apply, privateSwapEquiv_apply, kroneckerMap_apply,
    SubState.matrix_basis, single_apply, hs]
end SharedRecReg

namespace SharedOnline

section
variable {k : ℕ} {Cm Yr S Cell : Type*} {Dm : Fin k → Type*}
  [Fintype Cm] [∀ i, Fintype (Dm i)] [∀ i, DecidableEq (Dm i)]
  [DecidableEq Yr] [DecidableEq S] [DecidableEq Cell]
/-- Framing the private swap by an identity is the corresponding basis permutation. -/
theorem one_kronecker_swapUnitary (ME : SharedMultiExtractor k Cm Dm S) :
    (1 : Matrix Yr Yr ℂ) ⊗ₖ SharedRecReg.swapUnitary (Cell := Cell) ME =
      basisMatrix (Equiv.prodCongr (Equiv.refl Yr) (SharedRecReg.privateSwapEquiv ME)) := by
  ext ⟨y, s, R⟩ ⟨z, r, R'⟩
  simp only [SharedRecReg.swapUnitary, kroneckerMap_apply, Matrix.one_apply, basisMatrix_apply,
    Equiv.prodCongr_apply]
  split_ifs <;> simp_all

variable [DecidableEq Cm] [Fintype Yr] [Fintype S] [Fintype Cell]

/-- Exact recording-port conjugacy, ePrint 2025/2166, Lemma 9.13, p. 67. -/
theorem recordUnitary_swap_conjugacy (ME : SharedMultiExtractor k Cm Dm S)
    (U : Matrix (Yr × Cell) (Yr × Cell) ℂ) :
    ((1 : Matrix (SharedTpIC k Cm × Yr) (SharedTpIC k Cm × Yr) ℂ) ⊗ₖ SharedRecReg.swapUnitary ME)ᴴ *
      sharedRecordUnitary U * (1 ⊗ₖ SharedRecReg.swapUnitary ME) = sharedRecordMEUnitary ME U := by
  rw [one_kronecker_swapUnitary, conjTranspose_basisMatrix_mul_mul_basisMatrix]
  ext ⟨⟨q, y⟩, s, R⟩ ⟨⟨p, z⟩, r, R'⟩
  exact recordUnitary_swap_apply ME U q p y z s r R R'
variable {Z : Type*} [Fintype Z] [DecidableEq Z] [AddGroup Z]
/-- The private recording swap commutes with purified extraction, ePrint 2025/2166,
Lemma 9.7, p. 69. -/
theorem extractUnitary_swap_conjugacy (ME : SharedMultiExtractor k Cm Dm S)
    (code : TpDCode k Dm Z) :
    ((1 : Matrix (SharedTpIC k Cm × Z) (SharedTpIC k Cm × Z) ℂ) ⊗ₖ SharedRecReg.swapUnitary ME)ᴴ *
      reindex (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)
        (sharedExtractUnitary ME code ⊗ₖ
          (1 : Matrix (SharedRecReg k Cm Dm Cell) (SharedRecReg k Cm Dm Cell) ℂ)) *
      (1 ⊗ₖ SharedRecReg.swapUnitary ME) =
      reindex (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)
        (sharedExtractUnitary ME code ⊗ₖ (1 : Matrix (SharedRecReg k Cm Dm Cell)
          (SharedRecReg k Cm Dm Cell) ℂ)) := by
  rw [one_kronecker_swapUnitary, conjTranspose_basisMatrix_mul_mul_basisMatrix]
  ext ⟨⟨q, y⟩, s, R⟩ ⟨⟨p, z⟩, r, R'⟩
  simp only [submatrix_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
    SharedRecReg.privateSwapEquiv_apply, reindex_apply, Equiv.prodAssoc_symm_apply,
    kroneckerMap_apply, sharedExtractUnitary_apply, Matrix.one_apply]
  by_cases hs : s = r
  · subst r
    have hr : SharedRecReg.swap ME s R = SharedRecReg.swap ME s R' ↔ R = R' :=
      (SharedRecReg.swapEquiv ME s).injective.eq_iff
    simp only [hr]
  · simp only [hs, and_false, ite_false, zero_mul]
end

end SharedOnline

namespace SharedRecReg
variable {k : ℕ} {Cm Cell S T : Type*} {Dm : Fin k → Type*}
  [Fintype Cm] [∀ i, Fintype (Dm i)] [∀ i, DecidableEq (Dm i)]
/-- Extractors agreeing on occupied keys induce the same swap on that basis state. -/
theorem swap_eq_of_extract_eq (ME : SharedMultiExtractor k Cm Dm S)
    (ME' : SharedMultiExtractor k Cm Dm T) (s : S) (t : T) (bot : Cell)
    (R : SharedRecReg k Cm Dm Cell)
    (h : ∀ q ∈ occupied bot R, ME.extract q s = ME'.extract q t) :
    swap ME s R = swap ME' t R := by
  exact swap_eq_of_extract_eq_on_occupied
    (⟨fun q ↦ Sum.elim (ME.extract q) (ME'.extract q)⟩ :
      SharedMultiExtractor k Cm Dm (S ⊕ T)) (.inl s) (.inr t) bot R h
/-- Extend labels on a finite key set using fixed fallback values on other keys. -/
@[expose]
noncomputable def restrictedExtractor (ME : SharedMultiExtractor k Cm Dm S)
    (keys : Finset (SharedTpIC k Cm)) (s₀ : S) :
    SharedMultiExtractor k Cm Dm (∀ q : keys, TpDLen k Dm q.1.1) :=
  open Classical in
  ⟨fun q l ↦ if h : q ∈ keys then l ⟨q, h⟩ else ME.extract q s₀⟩
/-- On an occupied-key sector, the swap is controlled only by that sector's labels. -/
theorem swap_restrictedExtractor (ME : SharedMultiExtractor k Cm Dm S)
    (keys : Finset (SharedTpIC k Cm)) (s₀ s : S) (bot : Cell) (R : SharedRecReg k Cm Dm Cell)
    (hR : occupied bot R ⊆ keys) :
    swap (restrictedExtractor ME keys s₀) (fun q ↦ ME.extract q.1 s) R = swap ME s R := by
  apply swap_eq_of_extract_eq _ _ _ _ bot
  intro q hq
  simp [restrictedExtractor, hR hq]
end SharedRecReg

namespace SharedOnline

section
variable {k : ℕ} {Cm Cell S Q : Type*} {Dm : Fin k → Type*}
  [Fintype Cm] [DecidableEq Cm] [∀ i, Fintype (Dm i)] [∀ i, DecidableEq (Dm i)]
  [Fintype Cell] [DecidableEq Cell] [Fintype S] [DecidableEq S]
  [Fintype Q] [DecidableEq Q]
/-- Occupied-key sectors lift uniform sector bounds to the coherent recording register. -/
theorem l2_opNorm_recordingDefect_le
    (ME : SharedMultiExtractor k Cm Dm S) (M : Matrix (Q × S) (Q × S) ℂ)
    (g : S → ℕ) (bot : Cell) (t : ℕ) (c : ℝ) (hc : 0 ≤ c)
    (s₀ : S)
    (hlocal : ∀ keys : Finset (SharedTpIC k Cm),
      ‖permutationDefect
          (fun s ↦ SharedRecReg.swapEquiv (SharedRecReg.restrictedExtractor ME keys s₀)
            (fun q ↦ ME.extract q.1 s)) M *
        diagonal (fun a : Q × S × SharedRecReg k Cm Dm Cell ↦
          if g a.2.1 + keys.card ≤ t then (1 : ℂ) else 0)‖ ≤ c) :
    ‖permutationDefect (SharedRecReg.swapEquiv ME) M *
      diagonal (fun a : Q × S × SharedRecReg k Cm Dm Cell ↦
        if g a.2.1 + SharedRecReg.population bot a.2.2 ≤ t then (1 : ℂ) else 0)‖ ≤ c := by
  classical
  let β : Q × S × SharedRecReg k Cm Dm Cell → Finset (SharedTpIC k Cm) :=
    fun a ↦ SharedRecReg.occupied bot a.2.2
  refine l2_opNorm_le_of_submatrix_le β β ?_ hc ?_
  · intro a b hab
    rw [mul_diagonal] at hab
    have hd := left_ne_zero_of_mul hab
    unfold permutationDefect at hd
    have hn := right_ne_zero_of_mul hd
    split_ifs at hn with h₁ h₂ h₂
    · simp at hn
    · change SharedRecReg.occupied bot a.2.2 = SharedRecReg.occupied bot b.2.2
      rw [h₁]
      exact SharedRecReg.occupied_swap ME a.2.1 bot b.2.2
    · change SharedRecReg.occupied bot a.2.2 = SharedRecReg.occupied bot b.2.2
      rw [h₂]
      exact SharedRecReg.occupied_swap ME b.2.1 bot b.2.2
    · simp at hn
  · intro keys
    let K := permutationDefect
      (fun s ↦ SharedRecReg.swapEquiv (SharedRecReg.restrictedExtractor ME keys s₀)
        (fun q ↦ ME.extract q.1 s)) M *
      diagonal (fun a : Q × S × SharedRecReg k Cm Dm Cell ↦
        if g a.2.1 + keys.card ≤ t then (1 : ℂ) else 0)
    have he : (permutationDefect (SharedRecReg.swapEquiv ME) M *
        diagonal (fun a : Q × S × SharedRecReg k Cm Dm Cell ↦
          if g a.2.1 + SharedRecReg.population bot a.2.2 ≤ t then (1 : ℂ) else 0)).submatrix
          (Subtype.val : {a // β a = keys} → _) (Subtype.val : {a // β a = keys} → _) =
        K.submatrix (Subtype.val : {a // β a = keys} → _)
          (Subtype.val : {a // β a = keys} → _) := by
      ext a b
      have hb : SharedRecReg.occupied bot b.1.2.2 = keys := b.2
      have hs (s : S) := SharedRecReg.swap_restrictedExtractor ME keys s₀ s bot b.1.2.2
        (Finset.Subset.trans (Finset.Subset.refl _) (by rw [hb]))
      simp only [submatrix_apply, mul_diagonal, permutationDefect, SharedRecReg.swapEquiv,
        Equiv.coe_fn_mk, hs, SharedRecReg.population, hb, K]
      rfl
    rw [he]
    exact (l2_opNorm_submatrix_le_of_injective K Subtype.val_injective
      Subtype.val_injective).trans (hlocal keys)
end

section readSectors
variable {k : ℕ} {Cm Cell S A : Type*} {Dm : Fin k → Type*}
  [Fintype Cm] [DecidableEq Cm] [∀ i, Fintype (Dm i)] [∀ i, DecidableEq (Dm i)]
  [Fintype Cell] [DecidableEq Cell] [Fintype S] [DecidableEq S]
  [Fintype A]

/-- Orthogonal occupied-key sectors bound the whole retained-answer stack by their maximum.
No measurement of the coherent recording register is performed. -/
theorem l2_opNorm_readRecordingDefect_le
    (ME : SharedMultiExtractor k Cm Dm S) (M : A → Matrix S S ℂ)
    (g : S → ℕ) (bot : Cell) (t : ℕ) (c : ℝ) (hc : 0 ≤ c) (s₀ : S)
    (hlocal : ∀ keys : Finset (SharedTpIC k Cm),
      ‖readPermutationDefect
        (fun s ↦ SharedRecReg.swapEquiv (SharedRecReg.restrictedExtractor ME keys s₀)
          (fun q ↦ ME.extract q.1 s)) M *
        diagonal (fun a : S × SharedRecReg k Cm Dm Cell ↦
          if g a.1 + keys.card ≤ t then (1 : ℂ) else 0)‖ ≤ c) :
    ‖readPermutationDefect (SharedRecReg.swapEquiv ME) M *
      diagonal (fun a : S × SharedRecReg k Cm Dm Cell ↦
        if g a.1 + SharedRecReg.population bot a.2 ≤ t then (1 : ℂ) else 0)‖ ≤ c := by
  classical
  let β : S × SharedRecReg k Cm Dm Cell → Finset (SharedTpIC k Cm) :=
    fun a ↦ SharedRecReg.occupied bot a.2
  refine l2_opNorm_le_of_submatrix_le (fun a ↦ β a.1) β ?_ hc ?_
  · intro a b hab
    rw [mul_diagonal] at hab
    have hd := left_ne_zero_of_mul hab
    unfold readPermutationDefect at hd
    have hn := right_ne_zero_of_mul hd
    split_ifs at hn with h₁ h₂ h₂
    · simp at hn
    · change SharedRecReg.occupied bot a.1.2 = SharedRecReg.occupied bot b.2
      rw [h₁]
      exact SharedRecReg.occupied_swap ME a.1.1 bot b.2
    · change SharedRecReg.occupied bot a.1.2 = SharedRecReg.occupied bot b.2
      rw [h₂]
      exact SharedRecReg.occupied_swap ME b.1 bot b.2
    · simp at hn
  · intro keys
    let K := readPermutationDefect
      (fun s ↦ SharedRecReg.swapEquiv (SharedRecReg.restrictedExtractor ME keys s₀)
        (fun q ↦ ME.extract q.1 s)) M *
      diagonal (fun a : S × SharedRecReg k Cm Dm Cell ↦
        if g a.1 + keys.card ≤ t then (1 : ℂ) else 0)
    have he : (readPermutationDefect (SharedRecReg.swapEquiv ME) M *
        diagonal (fun a : S × SharedRecReg k Cm Dm Cell ↦
          if g a.1 + SharedRecReg.population bot a.2 ≤ t then (1 : ℂ) else 0)).submatrix
        (Subtype.val : {a : (S × SharedRecReg k Cm Dm Cell) × A // β a.1 = keys} → _)
        (Subtype.val : {a // β a = keys} → _) =
        K.submatrix (Subtype.val : {a : (S × SharedRecReg k Cm Dm Cell) × A // β a.1 = keys} → _)
          (Subtype.val : {a // β a = keys} → _) := by
      ext a b
      have hb : SharedRecReg.occupied bot b.1.2 = keys := b.2
      have hs (s : S) := SharedRecReg.swap_restrictedExtractor ME keys s₀ s bot b.1.2
        (Finset.Subset.trans (Finset.Subset.refl _) (by rw [hb]))
      simp only [submatrix_apply, mul_diagonal, readPermutationDefect, SharedRecReg.swapEquiv,
        Equiv.coe_fn_mk, hs, SharedRecReg.population, hb, K]
      rfl
    rw [he]
    exact (l2_opNorm_submatrix_le_of_injective K Subtype.val_injective
      Subtype.val_injective).trans (hlocal keys)
end readSectors

section
variable {k : ℕ} {Cm Cell S Q : Type*} {Dm : Fin k → Type*}
  [Fintype Cm] [DecidableEq Cm] [∀ i, Fintype (Dm i)] [∀ i, DecidableEq (Dm i)]
  [Fintype Cell] [DecidableEq Cell] [Fintype S] [DecidableEq S]
  [Fintype Q] [DecidableEq Q]
/-- The entrywise recording defect is the ordinary-port commutator with the private swap. -/
theorem permutationDefect_eq_swap_commutator (ME : SharedMultiExtractor k Cm Dm S)
    (M : Matrix (Q × S) (Q × S) ℂ) :
    permutationDefect (SharedRecReg.swapEquiv (Cell := Cell) ME) M =
      (1 ⊗ₖ SharedRecReg.swapUnitary ME) *
        reindex (Equiv.prodAssoc Q S _) (Equiv.prodAssoc Q S _) (M ⊗ₖ 1) -
      reindex (Equiv.prodAssoc Q S _) (Equiv.prodAssoc Q S _) (M ⊗ₖ 1) *
        (1 ⊗ₖ SharedRecReg.swapUnitary ME) := by
  rw [one_kronecker_swapUnitary]
  ext ⟨q, s, v⟩ ⟨p, r, w⟩
  exact (controlledPermutation_commutator_apply (SharedRecReg.swapEquiv ME) M q p s r v w).symm
end

section
variable {k : ℕ} {Cm Cell S Q : Type} {Dm : Fin k → Type}
  [Fintype Cm] [DecidableEq Cm] [∀ i, Fintype (Dm i)] [∀ i, DecidableEq (Dm i)]
  [Fintype Cell] [DecidableEq Cell] [Fintype S] [DecidableEq S]
  [Fintype Q] [DecidableEq Q]
/-- The recording commutator source bound gives the Gram inequality
for the rotated ordinary port. -/
theorem posSemidef_rotated_port_difference_of_source_bound
    (ME : SharedMultiExtractor k Cm Dm S) (M : Matrix (Q × S) (Q × S) ℂ)
    (g : S → ℕ) (bot : Cell) (t : ℕ) (r : ℝ)
    (h : ‖permutationDefect (SharedRecReg.swapEquiv ME) M *
      diagonal (fun a : Q × S × SharedRecReg k Cm Dm Cell ↦
        if g a.2.1 + SharedRecReg.population bot a.2.2 ≤ t then (1 : ℂ) else 0)‖ ^ 2 ≤ r) :
    let V := (1 : Matrix Q Q ℂ) ⊗ₖ SharedRecReg.swapUnitary (Cell := Cell) ME
    let O := reindex (Equiv.prodAssoc Q S _) (Equiv.prodAssoc Q S _) (M ⊗ₖ 1)
    let P := (1 : Matrix Q Q ℂ) ⊗ₖ diagonal
      (fun a : S × SharedRecReg k Cm Dm Cell ↦
        if g a.1 + SharedRecReg.population bot a.2 ≤ t then (1 : ℂ) else 0)
    (r • (1 : Matrix (Q × S × SharedRecReg k Cm Dm Cell) _ ℂ) -
      ((O - Vᴴ * O * V) * P)ᴴ * ((O - Vᴴ * O * V) * P)).PosSemidef := by
  dsimp only
  have hv := kronecker_mem_unitary (one_mem (unitaryGroup Q ℂ))
    (SharedRecReg.swapUnitary_mem_unitaryGroup (Cell := Cell) ME)
  rw [source_rotated_difference_gram _ _ _
    (mem_unitaryGroup_iff'.mp hv) (mem_unitaryGroup_iff.mp hv),
    ← permutationDefect_eq_swap_commutator]
  have hp : (1 : Matrix Q Q ℂ) ⊗ₖ diagonal
      (fun a : S × SharedRecReg k Cm Dm Cell ↦
        if g a.1 + SharedRecReg.population bot a.2 ≤ t then (1 : ℂ) else 0) =
      diagonal (fun a : Q × S × SharedRecReg k Cm Dm Cell ↦
        if g a.2.1 + SharedRecReg.population bot a.2.2 ≤ t then (1 : ℂ) else 0) := by
    rw [← diagonal_one, diagonal_kronecker_diagonal]
    simp only [one_mul]
  rw [hp]
  exact MatrixMap.posSemidef_scalar_sub_gram_of_norm_sq_le _ h
end

section recordGrade

variable {k : ℕ} {Cm Yr S Cell : Type*} {Dm : Fin k → Type*}
  [Fintype Cm] [DecidableEq Cm] [∀ i, Fintype (Dm i)]
  [DecidableEq S] [DecidableEq Cell]

/-- A recording call preserves the private basis state and increases occupied keys by at most
one, even for a coherent input tuple. -/
theorem recordUnitary_population_le (bot : Cell) (U : Matrix (Yr × Cell) (Yr × Cell) ℂ)
    (a b : (SharedTpIC k Cm × Yr) × (S × SharedRecReg k Cm Dm Cell))
    (h : sharedRecordUnitary U a b ≠ 0) :
    a.2.1 = b.2.1 ∧ SharedRecReg.population bot a.2.2 ≤ SharedRecReg.population bot b.2.2 + 1 := by
  have hl := cellControlled_locality SharedRecReg.equiv Prod.fst U a b h
  refine ⟨hl.2.1, SharedRecReg.population_le_of_eq_off_key bot b.2.2 a.2.2 a.1.1
    hl.2.2.1 ?_⟩
  intro p _ t
  exact congrFun hl.2.2.2 ⟨p, t⟩

variable [∀ i, DecidableEq (Dm i)]

/-- Extraction-indexed recording has the same population cost as unsplit recording. -/
theorem recordMEUnitary_population_le (ME : SharedMultiExtractor k Cm Dm S) (bot : Cell)
    (U : Matrix (Yr × Cell) (Yr × Cell) ℂ)
    (a b : (SharedTpIC k Cm × Yr) × (S × SharedRecReg k Cm Dm Cell))
    (h : sharedRecordMEUnitary ME U a b ≠ 0) :
    a.2.1 = b.2.1 ∧ SharedRecReg.population bot a.2.2 ≤ SharedRecReg.population bot b.2.2 + 1 := by
  have hl := cellControlled_locality (SharedRecReg.equiv.trans (Equiv.prodComm _ _))
    (fun p ↦ (⟨p.1, ME.extract p.1 p.2⟩ : SharedTpICD k Cm Dm)) U a b h
  refine ⟨hl.2.1, SharedRecReg.population_le_of_eq_off_key bot b.2.2 a.2.2 a.1.1
    (fun p _ ↦ congrFun hl.2.2.2 p) ?_⟩
  intro p hp t
  exact hl.2.2.1 ⟨p, t⟩ fun he ↦ hp (congrArg Sigma.fst he)

end recordGrade

end SharedOnline

namespace SharedVCOracle

variable {k : ℕ} {X Y Cm Z Yr Cell : Type}
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Cm] [DecidableEq Cm] [Fintype Z] [DecidableEq Z] [AddGroup Z]
  [Fintype Yr] [DecidableEq Yr] [Fintype Cell] [DecidableEq Cell]
  {Dm : Fin k → Type} [∀ i, Fintype (Dm i)] [∀ i, DecidableEq (Dm i)]
  (E : SharedVCOracle X Y) (ME : SharedMultiExtractor k Cm Dm E.S) (code : TpDCode k Dm Z)
  (bot : Cell) (g : E.S → ℕ)

/-- An ordinary or extraction call with a passive record increases the joint grade by at most
one if the ordinary ports increase the private grade by at most one. -/
theorem withRecReg_U_grade
    (hE : ∀ i a b s r, E.U i (a, s) (b, r) ≠ 0 → g s ≤ g r + 1)
    (p : Unit ⊕ Unit) (a b : sharedExtIn X Y k Cm Z p)
    (s r : E.S × SharedRecReg k Cm Dm Cell)
    (h : (E.withRecReg ME code bot).U p (a, s) (b, r) ≠ 0) :
    g s.1 + SharedRecReg.population bot s.2 ≤ g r.1 + SharedRecReg.population bot r.2 + 1 := by
  change ((E.withExtract ME code).U p (a, s.1) (b, r.1) *
    (1 : Matrix (SharedRecReg k Cm Dm Cell) _ ℂ) s.2 r.2) ≠ 0 at h
  have hr : s.2 = r.2 := by
    by_contra hn
    exact h (by simp [hn])
  have hu := left_ne_zero_of_mul h
  have hg : g s.1 ≤ g r.1 + 1 := by
    rcases p with i | u
    · exact hE i a b s.1 r.1 hu
    · obtain ⟨ta, za⟩ := a
      obtain ⟨tb, zb⟩ := b
      change sharedExtractUnitary ME code ((ta, za), s.1) ((tb, zb), r.1) ≠ 0 at hu
      rw [sharedExtractUnitary_apply] at hu
      split_ifs at hu with he
      · exact he.2.2 ▸ Nat.le_succ _
      · exact (hu rfl).elim
  rw [hr]
  omega

/-- Every port of the unsplit recording world raises the joint private/record grade by at most
one. This is a matrix-entry statement and preserves coherent port choice. -/
theorem withRecord_U_grade
    (hE : ∀ i a b s r, E.U i (a, s) (b, r) ≠ 0 → g s ≤ g r + 1)
    (U : Matrix (Yr × Cell) (Yr × Cell) ℂ) (hU : U ∈ unitaryGroup (Yr × Cell) ℂ)
    (p : (Unit ⊕ Unit) ⊕ Unit) (a b : sharedRecIn X Y k Cm Z Yr p)
    (s r : E.S × SharedRecReg k Cm Dm Cell)
    (h : (E.withRecord ME code bot U hU).U p (a, s) (b, r) ≠ 0) :
    g s.1 + SharedRecReg.population bot s.2 ≤ g r.1 + SharedRecReg.population bot r.2 + 1 := by
  rcases p with p | u
  · exact withRecReg_U_grade E ME code bot g hE p a b s r h
  · obtain ⟨he, hp⟩ := SharedOnline.recordUnitary_population_le bot U (a, s) (b, r) h
    dsimp at he hp
    rw [he]
    omega

/-- Every port of the extraction-indexed recording world has the same joint grade bound. -/
theorem withRecordME_U_grade
    (hE : ∀ i a b s r, E.U i (a, s) (b, r) ≠ 0 → g s ≤ g r + 1)
    (U : Matrix (Yr × Cell) (Yr × Cell) ℂ) (hU : U ∈ unitaryGroup (Yr × Cell) ℂ)
    (p : (Unit ⊕ Unit) ⊕ Unit) (a b : sharedRecIn X Y k Cm Z Yr p)
    (s r : E.S × SharedRecReg k Cm Dm Cell)
    (h : (E.withRecordME ME code bot U hU).U p (a, s) (b, r) ≠ 0) :
    g s.1 + SharedRecReg.population bot s.2 ≤ g r.1 + SharedRecReg.population bot r.2 + 1 := by
  rcases p with p | u
  · exact withRecReg_U_grade E ME code bot g hE p a b s r h
  · obtain ⟨he, hp⟩ := SharedOnline.recordMEUnitary_population_le ME bot U (a, s) (b, r) h
    dsimp at he hp
    rw [he]
    omega

end SharedVCOracle

end Quantum
