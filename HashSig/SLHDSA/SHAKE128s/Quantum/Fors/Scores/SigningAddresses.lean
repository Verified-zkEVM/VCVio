/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Scores.Adaptive
public import HashSig.SLHDSA.SHAKE128s.Quantum.Randomizer.Gate
import HashSig.SLHDSA.SHAKE128s.Proof.HashSeparation

/-!
# Occupation of a fresh frame's signing-address family

For each basis database the directly queried cells can be charged separately from all
honest SHAKE accesses. Even an unbounded number of earlier honest calls in this single-key
model contributes at most two randomizer values to the occupied family of a new frame.
-/

public section

open Quantum

namespace SLHDSA.SHAKE128s.AdaptiveFors

/-- Possible honest raw cells before signing a fresh framed message. This includes every
tweakable input, every deterministic randomizer input, and the digests of earlier frames. -/
def HonestCell (pk : PublicKey) (prf : Digest) (past : Finset Bytes) (x : Bytes) : Prop :=
  (∃ a payload, x = Hashing.tweakableInput pk.seed a payload) ∨
  (∃ m, x = Hashing.randomizerInput prf pk.seed m) ∨
    ∃ r m, m ∈ past ∧ x = Hashing.messageInput r pk m

/-- An honest call can use the digest address of a fresh frame only if the randomizer
is the public seed or the secret PRF key. -/
theorem honest_digest_alias {pk : PublicKey} {prf r : Digest} {past : Finset Bytes}
    {m : Bytes} (fresh : m ∉ past) (h : HonestCell pk prf past (Hashing.messageInput r pk m)) :
    r = pk.seed ∨ r = prf := by
  rcases h with ⟨a, payload, ha⟩ | ⟨msg, he⟩ | ⟨s, msg, hm, he⟩
  · exact Or.inl (HashSeparation.message_tweakable_overlap ha).1
  · exact Or.inr (RandomizerGate.messageInput_eq_randomizerInput_iff _ _ _ _ _ _ he)
  · exact False.elim (fresh ((Hashing.messageInput_injective he).2.2 ▸ hm))

variable {X Y : Type}

/-- Basiswise provenance of the occupied cells. The exceptional set may depend on the
basis database. No classical log or measurement of an adversary query is required. -/
def Explained (D : Database X Y) (honest : X → Prop) (q : ℕ) : Prop :=
  ∃ cells : Finset X, cells.card ≤ q ∧ ∀ x, (D x).isSome → x ∈ cells ∨ honest x

/-- The empty compressed database needs no direct-query charge. -/
theorem explained_empty (honest : X → Prop) : Explained (Database.empty : Database X Y) honest 0 :=
  ⟨∅, by simp, by simp⟩

/-- Extending the set of authorized honest addresses preserves provenance. -/
theorem Explained.mono {D : Database X Y} {old new : X → Prop} {q : ℕ}
    (h : Explained D old q) (hw : ∀ i, old i → new i) : Explained D new q := by
  obtain ⟨c, hc, hD⟩ := h
  exact ⟨c, hc, fun i hi => (hD i hi).imp_right (hw i)⟩

variable [Fintype X] [DecidableEq X]

/-- One adversary query touches at most one additional cell along a nonzero matrix entry. -/
theorem Explained.direct [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
    {D D' : Database X Y} {honest : X → Prop} {q : ℕ} (h : Explained D honest q)
    {i j : X × Y} (hO : compressedOracle X Y (j, D') (i, D) ≠ 0) : Explained D' honest (q + 1) := by
  obtain ⟨c, hc, hD⟩ := h
  obtain he := eq_update_of_compressedOracle_apply_ne_zero hO
  refine ⟨insert i.1 c, (Finset.card_insert_le ..).trans (by omega), ?_⟩
  intro x hx
  by_cases hi : x = i.1
  · exact Or.inl (Finset.mem_insert.mpr (Or.inl hi))
  · rw [he, Function.update_of_ne hi] at hx
    exact (hD x hx).imp_left Finset.mem_insert_of_mem

/-- Honest calls preserve the number charged to direct queries. -/
theorem Explained.honest [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
    {D D' : Database X Y} {allowed : X → Prop} {q : ℕ} (h : Explained D allowed q)
    {i j : X × Y} (hi : allowed i.1) (hO : compressedOracle X Y (j, D') (i, D) ≠ 0) :
    Explained D' allowed q := by
  obtain ⟨c, hc, hD⟩ := h
  obtain he := eq_update_of_compressedOracle_apply_ne_zero hO
  refine ⟨c, hc, ?_⟩
  intro x hx
  by_cases heq : x = i.1
  · exact Or.inr (heq ▸ hi)
  · rw [he, Function.update_of_ne heq] at hx
    exact hD x hx

omit [Fintype X] [DecidableEq X] in
/-- For any finite raw address window carrying the full randomizer family, prior direct
queries and the two possible honest aliases suffice for the occupied-randomizer charge. -/
theorem occupied_randomizers_le {D : Database X Y} (bytes : X → Bytes) (pk : PublicKey)
    (prf : Digest) (past : Finset Bytes) (m : Bytes) (fresh : m ∉ past)
    (addr : Digest → X) (raw : ∀ r, bytes (addr r) = Hashing.messageInput r pk m) {q : ℕ}
    (hD : Explained D (fun x => HonestCell pk prf past (bytes x)) q) :
    (Finset.univ.filter fun r => (D (addr r)).isSome).card ≤ q + 2 := by
  classical
  obtain ⟨c, hc, he⟩ := hD
  have inj : Function.Injective addr := by
    intro r s h
    have h' := congrArg bytes h
    rw [raw, raw] at h'
    exact (Hashing.messageInput_injective h').1
  have sub : (Finset.univ.filter fun r => (D (addr r)).isSome) ⊆
      (Finset.univ.filter fun r => addr r ∈ c) ∪ {pk.seed, prf} := by
    intro r hr
    rcases he _ (Finset.mem_filter.mp hr).2 with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    · rw [raw] at h
      exact Finset.mem_union_right _ (by simpa using honest_digest_alias fresh h)
  have hl : (Finset.univ.filter fun r => addr r ∈ c).card ≤ c.card :=
    Finset.card_le_card_of_injOn addr (fun r hr => (Finset.mem_filter.mp hr).2) inj.injOn
  have hr := Finset.card_insert_le pk.seed ({prf} : Finset Digest)
  have hu := (Finset.card_le_card sub).trans (Finset.card_union_le ..)
  simp only [Finset.card_singleton] at hr
  omega

/-- The memoized one-step estimate with the SHAKE-128s raw address family. Direct queries
control outside occupancy. The deficit profile of the remaining eligible candidates is an
independent hypothesis. All fibres use the same incoming joint workspace/database state. -/
theorem fresh_frame_bound {E : Type} [Fintype E] [Fintype Y] [DecidableEq Y] [Nonempty Y]
    (enc : Y ≃ HashOutput) (fallback : Y) (bytes : X → Bytes) (pk : PublicKey) (prf : Digest)
    (ledger : E → ForsCoverage.Disclosures) (signed : E → Finset X) (past : E → Finset Bytes)
    (m : E → Bytes) (addr : E → Digest → X) (memo : E → Bytes → Option Digest)
    (ψ : E → Database X Y → ℂ) (q : ℕ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hmemo : ∀ e, memo e (m e) = none) (fresh : ∀ e, m e ∉ past e)
    (raw : ∀ e r, bytes (addr e r) = Hashing.messageInput r pk (m e))
    (hstate : (∑ e, ∑ D, ‖ψ e D‖ ^ 2) ≤ 1)
    (hc : ∀ e r t, fibre ψ e (addr e r) t none ≠ 0 →
      ((activating enc (ledger e) (signed e) (addr e r) t).card : ℝ) / Fintype.card Y ≤ δ)
    (hD : ∀ e D, ψ e D ≠ 0 → Explained D (fun x => HonestCell pk prf (past e) (bytes x)) q) :
    memoizedActivation fallback enc ledger signed memo m addr ψ ≤
      2 * (δ + ((q : ℝ) + 2) / 2 ^ 128) := by
  have hcard : Fintype.card Digest = 2 ^ 128 := Fintype.card_bitVec _
  have h := memoizedActivation_le_of_fresh fallback enc ledger signed memo m addr ψ hmemo
    δ hδ (q + 2) hstate hc fun e D hn =>
      occupied_randomizers_le bytes pk prf (past e) (m e) (fresh e) (addr e) (raw e) (hD e D hn)
  simpa only [hcard, Nat.cast_add, Nat.cast_ofNat, Nat.cast_pow] using h

/-- The occupied-family contribution at the stated cap, including honest aliases. -/
theorem occupied_charge_at_cap :
    (2 ^ 64 : ℝ) * (2 * ((2 ^ 48 + 2) / 2 ^ 128)) = (2 : ℝ)⁻¹ ^ 15 + (2 : ℝ)⁻¹ ^ 62 := by norm_num

end SLHDSA.SHAKE128s.AdaptiveFors
