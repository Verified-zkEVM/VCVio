/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.OracleComp.QueryTracking.Structures

/-!
# Descent along a path of slots in a cache

Some inputs of a cache sit in *slots* (`slot : ι → Option K`). Each slot `k` has an honest input
`honest k` and a target value `target k`. A cached answer `u` at `x` *matches* its slot `k` when
`out x u = target k`. The provenance hypothesis says that a cached input in a slot that matches
the slot's target is the honest input of the slot, unless a flag holds.

A path is a list of inputs with their slots, all cached. Along the path, the honest input of each
next slot pins the previous answer: if the next input is honest, the previous cached answer
matches its slot. If the last answer matches its slot, then the flag holds or every input on the
path is honest (`OracleSpec.QueryCache.flag_or_forall_honest_of_chain`). The proof descends the
path from its last element.

In a hash tree, the slots are the node positions, the honest inputs are the inputs that the
honest key computes, and the payload of an honest input fixes its children's values.
-/

public section

namespace OracleSpec.QueryCache

variable {ι K V : Type} {spec : OracleSpec ι}

/-- The cached answer at `x` exists and matches the target of the slot `k`. -/
@[expose] def Matches (c : spec.QueryCache) (target : K → V) (out : (x : ι) → spec.Range x → V)
    (x : ι) (k : K) : Prop :=
  ∃ u, c x = some u ∧ out x u = target k

/-- **Descent along a path of slots.** Suppose that every cached input in a slot whose answer
matches the slot's target is honest or the flag holds. Take a path of inputs in their slots such
that an honest next input forces the previous cached answer to match its slot. If the last answer
matches its slot, then the flag holds or every input on the path is honest. -/
theorem flag_or_forall_honest_of_chain (c : spec.QueryCache) (slot : ι → Option K)
    (honest : K → ι) (target : K → V) (out : (x : ι) → spec.Range x → V) (flag : Prop)
    (prov : ∀ x k u, c x = some u → slot x = some k → out x u = target k → x = honest k ∨ flag)
    (path : List (ι × K)) (inSlot : ∀ p ∈ path, slot p.1 = some p.2)
    (edge : path.IsChain fun a b => b.1 = honest b.2 → c.Matches target out a.1 a.2)
    (last : ∀ p ∈ path.getLast?, c.Matches target out p.1 p.2) :
    flag ∨ ∀ p ∈ path, p.1 = honest p.2 := by
  have honestOf (p : ι × K) (hp : p ∈ path) (m : c.Matches target out p.1 p.2) :
      p.1 = honest p.2 ∨ flag := by
    obtain ⟨u, hu, ho⟩ := m
    exact prov p.1 p.2 u hu (inSlot p hp) ho
  induction path with
  | nil => simp
  | cons a rest ih =>
    have restHonest : flag ∨ ∀ p ∈ rest, p.1 = honest p.2 := by
      cases rest with
      | nil => simp
      | cons b rest' =>
        exact ih (fun p hp => inSlot p (List.mem_cons_of_mem a hp)) edge.tail
          (by simpa using last) fun p hp => honestOf p (List.mem_cons_of_mem a hp)
    rcases restHonest with h | h
    · exact .inl h
    have aMatches : c.Matches target out a.1 a.2 := by
      cases rest with
      | nil => simpa using last
      | cons b rest' =>
        exact (List.isChain_cons_cons.mp edge).1 (h b (List.mem_cons_self ..))
    rcases honestOf a (List.mem_cons_self ..) aMatches with ha | ha
    · exact .inr fun p hp => (List.mem_cons.mp hp).elim (· ▸ ha) (h p)
    · exact .inl ha

end OracleSpec.QueryCache
