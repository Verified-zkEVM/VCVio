/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.OracleComp.QueryTracking.RandomOracle.ObservationBind

/-!
# An adaptive second address and a reread across the bind
-/

@[expose] public section
open OracleSpec OracleComp

namespace ObservationBindTest

abbrev cells := ofFn (fun _ : Fin 3 => Bool)

def read (i : Fin 3) : OracleComp (unifSpec + cells) Bool :=
  liftM ((unifSpec + cells).query (.inr i))

def rest (b : Bool) := read 0 >>= fun _ => read (if b then 1 else 2)

example : ReadsAtMost (R := fun _ : Fin 3 => Bool) 0 (pure true) := by
  intro g z hz
  simp [fixedTableLoggedRun] at hz
  subst z
  simp

private theorem read_run (i : Fin 3) (g : Fin 3 → Bool) (c : cells.QueryCache) :
    ∃ b c', fixedTableLoggedRun (R := fun _ : Fin 3 => Bool) (read i) g c =
      pure ((b, [⟨i, b⟩]), c') ∧ c' i ≠ none := by
  unfold read
  rw [fixedTableLoggedRun_hashQuery]
  cases hc : c i with
  | none =>
    rw [QueryImpl.withCaching_run_none _ hc]
    exact ⟨g i, c.cacheQuery i (g i), rfl, by simp⟩
  | some b =>
    rw [QueryImpl.withCaching_run_some _ hc]
    exact ⟨b, c, rfl, by simp [hc]⟩

theorem twoKeys : ReadsAtMost (R := fun _ : Fin 3 => Bool) 2 (read 0 >>= rest) := by
  apply ReadsAtMost.bind_of_remaining
  intro g x hx y hy
  obtain ⟨b, c, hb, hc⟩ := read_run 0 g ∅
  rw [hb, support_pure, Set.mem_singleton_iff] at hx
  subst x
  obtain ⟨u, d, hu, _⟩ := read_run 0 g c
  obtain ⟨v, e, hv, _⟩ := read_run (if b then 1 else 2) g d
  simp only [rest, fixedTableLoggedRun_bind, hu, pure_bind, hv, map_pure, support_pure,
    Set.mem_singleton_iff] at hy
  subst y
  simp only [Fin.isValue, freshKeysOfLog_cons, freshKeysOfLog_nil, insert_empty_eq,
    Finset.card_singleton, newQueryKeys, List.cons_append, List.nil_append, Finset.filter_insert,
    hc, ↓reduceIte]
  exact (Nat.add_le_add_left (Finset.card_filter_le _ _) 1).trans (by simp)

end ObservationBindTest
