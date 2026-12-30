/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import VCVio.Schemes.BLS.Oracle

/-! # Invariants of the BLS indexed cache

Insertion indices are bounded by the counter and identify messages uniquely. The bad flag
records a signing request at the selected index. These facts connect freshness in the
Boneh–Lynn–Shacham game to the reduction's abort condition.
-/

public section

open OracleComp OracleSpec

namespace BLS

/-- Cache indices identify distinct messages, precede the insertion counter, and witness every
raised abort flag through a signing request at the selected index. -/
structure IndexInv {V M : Type} (j : Option ℕ) (s : OracleState V M) : Prop where
  /-- Every cached index is below the insertion counter. -/
  bounded : ∀ msg v i, s.cache msg = some (v, i) → i < s.count
  /-- Two entries with the same index belong to the same message. -/
  unique : ∀ m n v w i, s.cache m = some (v, i) → s.cache n = some (w, i) → m = n
  /-- A raised flag has a signing request at the selected index as witness. -/
  flagged : s.bad = true → ∃ msg ∈ s.signed, ∃ v i,
    j = some i ∧ s.cache msg = some (v, i)

/-- The empty indexed oracle satisfies its cache and abort invariants. -/
theorem indexInv_empty {V M : Type} (j : Option ℕ) :
    IndexInv j (OracleState.empty : OracleState V M) := by
  constructor <;> simp [OracleState.empty]

private theorem indexInv_insert {V M : Type} [DecidableEq M] {j : Option ℕ}
    {s : OracleState V M} (hs : IndexInv j s) (msg : M) (v : V)
    (hc : s.cache msg = none) : IndexInv j (s.insert j msg v) := by
  obtain ⟨hb, hu, hf⟩ := hs
  constructor <;> grind (splitImp := true) [OracleState.insert]

private theorem indexInv_recordSign {V M : Type} {j : Option ℕ}
    {s : OracleState V M} (hs : IndexInv j s) (msg : M) (v : V) (i : ℕ)
    (hc : s.cache msg = some (v, i)) : IndexInv j (s.recordSign j msg i) := by
  refine ⟨hs.bounded, hs.unique, ?_⟩
  obtain ⟨-, -, hf⟩ := hs
  grind [OracleState.recordSign]

/-- Reading an indexed entry preserves the invariant and leaves that entry in the cache. -/
theorem indexedEntry_support_inv {V M : Type} [DecidableEq M]
    (draw : ℕ → ProbComp V) (j : Option ℕ) (msg : M) (s : OracleState V M)
    (hs : IndexInv j s) (z : (V × ℕ) × OracleState V M)
    (hz : z ∈ support ((indexedEntry draw j msg).run s)) :
    IndexInv j z.2 ∧ z.2.cache msg = some z.1 := by
  cases hc : s.cache msg <;>
    grind [indexedEntry, StateT.run, OracleState.insert, indexInv_insert]

/-- Every combined hash/signing step preserves the cache and abort invariants. -/
theorem indexedOracle_preserves_indexInv {V M G : Type} [DecidableEq M]
    (draw : ℕ → ProbComp V) (hash sign : V → G) (j : Option ℕ) :
    QueryImpl.PreservesInv (indexedOracle (M := M) draw hash sign j) (IndexInv j) := by
  intro t s hs z hz
  rcases t with (t | msg) | msg <;> obtain ⟨w, hw, rfl⟩ := mem_support_map_peel _ _ hz
  · exact hs
  · exact (indexedEntry_support_inv draw j msg s hs w hw).1
  · obtain ⟨hi, hc⟩ := indexedEntry_support_inv draw j msg s hs w hw
    exact indexInv_recordSign hi msg w.1.1 w.1.2 hc

/-- A fresh message at the guessed index implies that no abort has occurred. -/
theorem IndexInv.not_bad_of_fresh {V M : Type} {j : ℕ} {s : OracleState V M}
    (hs : IndexInv (some j) s) {msg : M} {v : V}
    (hc : s.cache msg = some (v, j)) (hf : msg ∉ s.signed) : s.bad = false := by
  by_contra hb
  obtain ⟨n, hn, w, i, hi, he⟩ := hs.flagged (by simpa using hb)
  cases hi
  exact hf (hs.unique n msg w v j he hc ▸ hn)

/-- The selected scalar has not yet been drawn exactly while the counter has not passed
its index; entries at that index agree with the recorded scalar. -/
structure SelectionInv {V M : Type} (j : ℕ) (s : OracleState V M) : Prop where
  /-- The selected value is absent before the selected insertion. -/
  pending : s.selected = none ↔ s.count ≤ j
  /-- Cached values at the selected index agree with the recorded value. -/
  selected : ∀ msg v, s.cache msg = some (v, j) → s.selected = some v

/-- The selected slot is pending in the empty state. -/
theorem selectionInv_empty {V M : Type} (j : ℕ) :
    SelectionInv j (OracleState.empty : OracleState V M) := by
  constructor <;> simp [OracleState.empty]

private theorem selectionInv_insert {V M : Type} [DecidableEq M] {j : ℕ}
    {s : OracleState V M} (hs : SelectionInv j s) (msg : M) (v : V) :
    SelectionInv j (s.insert (some j) msg v) := by
  constructor <;> grind [OracleState.insert, hs.pending, hs.selected]

/-- Every combined hash/signing step preserves the selected-value invariant. -/
theorem indexedOracle_preserves_selectionInv {V M G : Type} [DecidableEq M]
    (draw : ℕ → ProbComp V) (hash sign : V → G) (j : ℕ) :
    QueryImpl.PreservesInv (indexedOracle (M := M) draw hash sign (some j)) (SelectionInv j) := by
  have hentry (msg : M) (s : OracleState V M) (hs : SelectionInv j s)
      (z : (V × ℕ) × OracleState V M)
      (hz : z ∈ support ((indexedEntry draw (some j) msg).run s)) : SelectionInv j z.2 := by
    cases hc : s.cache msg <;> grind [indexedEntry, StateT.run, selectionInv_insert]
  intro t s hs z hz
  rcases t with (t | msg) | msg <;> obtain ⟨w, hw, rfl⟩ := mem_support_map_peel _ _ hz
  · exact hs
  · exact hentry msg s hs w hw
  · exact ⟨(hentry msg s hs w hw).pending, (hentry msg s hs w hw).selected⟩

/-- A hash lookup inserts at most one new message. -/
private theorem indexedEntry_count_le {V M : Type} [DecidableEq M]
    (draw : ℕ → ProbComp V) (j : Option ℕ) (msg : M) (s : OracleState V M)
    (z : (V × ℕ) × OracleState V M)
    (hz : z ∈ support ((indexedEntry draw j msg).run s)) : z.2.count ≤ s.count + 1 := by
  cases hc : s.cache msg <;> grind [indexedEntry, StateT.run, OracleState.insert]

/-- The number of distinct inserted messages is bounded by the sum of the direct-hash and
signing-query budgets, independently of the response distribution. -/
theorem simulateQ_indexedOracle_count_le {V M G α : Type} [DecidableEq M]
    (draw : ℕ → ProbComp V) (hash sign : V → G) (j : Option ℕ)
    (oa : OracleComp ((unifSpec + (M →ₒ G)) + (M →ₒ G)) α)
    (s : OracleState V M) (qH qS : ℕ)
    (hH : oa.IsQueryBoundP (· matches .inl (.inr _)) qH)
    (hS : oa.IsQueryBoundP (· matches .inr _) qS)
    (z : α × OracleState V M)
    (hz : z ∈ support ((simulateQ (indexedOracle draw hash sign j) oa).run s)) :
    z.2.count ≤ s.count + qH + qS := by
  have h := (hH.or hS).cost_le_of_mem_support_run_simulateQ OracleState.count
    (fun t ht st w hw => by
      rcases t with (t | msg) | msg
      · simp at ht
      all_goals
        obtain ⟨w', hw', rfl⟩ := mem_support_map_peel _ _ hw
        exact indexedEntry_count_le draw j msg st w' hw')
    (fun t ht st w hw => by
      rcases t with (t | msg) | msg <;> simp at ht
      obtain ⟨v, _, rfl⟩ := mem_support_map_peel _ _ hw
      exact le_rfl) s z hz
  omega

end BLS
