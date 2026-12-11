/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/

module
public import VCVio.CryptoFoundations.Rewinding.SubextractorOracle
meta import VCVio.CryptoFoundations.Rewinding.SubextractorOracle

/-!
# Subextractor regressions

* With one entry (`R = Unit`) the index is constant (`Q = 0`), and one step of the subextractor on
  a uniform table has the outcomes of the threshold step on the challenge pool, with the same
  costs: the first table is a uniform challenge, and the rest of its column is the rest of the pool.
* Early abort: on two entries with two values, the index is `0` exactly when they agree, so every
  resample at the index changes it. The step never succeeds, and costs the first run plus `γ`.
* With `k 0 = 1` the subextractor succeeds exactly when the first table is accepted. With
  `k 0 = N` it succeeds exactly when the whole column is accepted.
* Two rounds on two entries with two values, round `i` resampling entry `i`: the tree found has
  round `0` outermost and round `1` inside it, and costs four runs. `subextractor_sound` already
  states the nesting and each round's index; `TableTree.Accepting` does not state the order of a
  node's children, which this check fixes, and no library proof evaluates the nested subextractor
  at a sampler of function tables.
* `subextractor_success` at one entry with three values, a constant index (`Q = 0`) and `k 0 = 2`.
* A two-round tree of accepted tables whose grandchild changes the round-0 index: `Accepting` does
  not give the common trunk without the prefix hypothesis of `TableTree.Accepting.trunk`. Under an
  index with the prefix property, the same tree has the indices of the common trunk.
* The lazy subextractor on a one-key oracle with two values, for a prover that makes no query:
  with every run accepted and `k 0 = 2` it finds both answers in two runs; with runs accepted only
  on `true` it never succeeds at `k 0 = 2`, and at `k 0 = 1` it succeeds exactly on `true`.

The outcome lists, in the order of the coins, are checked by evaluation.
-/

public section

open OracleComp OracleSpec Rewinding
open scoped ENNReal

namespace VCVioTest.Subextractor

/-! ## A constant index is the threshold step -/

/-- On one entry with three values, a run succeeds off value two, at cost one. -/
@[expose] def offTwo (t : Unit → Fin 3) : ProbComp (Option (Fin 3) × ℕ) :=
  pure (if t () ≠ 2 then some (t ()) else none, 1)

/-- The step with a constant index and the threshold step on the pool have the same outcomes. -/
def constantIndexCheck : IO Unit := do
  let step := samplerOutcomes ($ᵗ (Unit → Fin 3) >>= subextractorStep offTwo (fun _ => ()) 5 2)
  let threshold := samplerOutcomes ((thresholdChildren
    (fun n => StateT.lift (ProbComp.uniformFin n)) (chargedChild fun c => offTwo (fun _ => c)) 2
    (challengePool (Fin 3))).run 0)
  unless step = threshold do
    throw <| IO.userError s!"subextractor: step {step} differs from threshold step {threshold}"
  unless step = [(some [0, 1], 2), (some [0, 1], 3), (some [1, 0], 2), (some [1, 0], 3), (none, 1)]
  do
    throw <| IO.userError s!"subextractor: unexpected outcome list {step}"

run_cmd liftM constantIndexCheck

/-! ## Early abort -/

/-- The index is `0` when the two entries agree and `1` otherwise. -/
@[expose] def flipIndex (j : Fin 2 → Fin 2) : Fin 2 := if j 0 = j 1 then 0 else 1

/-- Every run succeeds, at cost one. -/
@[expose] def acceptEvery (_ : Fin 2 → Fin 2) : ProbComp (Option Unit × ℕ) := pure (some (), 1)

/-- Resampling the entry at the index changes the index, so the only further table aborts: the
step never succeeds and costs `1 + γ` with `γ = 5`. -/
def earlyAbortCheck : IO Unit := do
  let outcomes :=
    samplerOutcomes ($ᵗ (Fin 2 → Fin 2) >>= subextractorStep acceptEvery flipIndex 5 2)
  unless outcomes = [(none, 6), (none, 6), (none, 6), (none, 6)] do
    throw <| IO.userError s!"subextractor: unexpected early-abort outcomes {outcomes}"

run_cmd liftM earlyAbortCheck

/-! ## Edge thresholds -/

/-- On one entry with three values, tables off value two are accepted. -/
@[expose] def acceptOffTwo (t : Unit → Fin 3) : Bool := t () ≠ 2

/-- On one entry with two values, every table is accepted. -/
@[expose] def acceptAll (_ : Unit → Fin 2) : Bool := true

/-- Success and cost at `k 0 = 1`, `k 0 = N` with one rejected value, and `k 0 = N` with every
value accepted. -/
def edgeCheck : IO Unit := do
  let one := (samplerOutcomes ($ᵗ (Unit → Fin 3) >>= subextractor (acceptRun acceptOffTwo)
    TableTree.node 1 (fun _ _ => ()) (fun _ => 1))).map fun z => (z.1.isSome, z.2)
  unless one = [(true, 1), (true, 1), (false, 1)] do
    throw <| IO.userError s!"subextractor: unexpected outcomes at k = 1: {one}"
  let full := (samplerOutcomes ($ᵗ (Unit → Fin 3) >>= subextractor (acceptRun acceptOffTwo)
    TableTree.node 1 (fun _ _ => ()) (fun _ => 3))).map fun z => (z.1.isSome, z.2)
  unless full = [(false, 3), (false, 3), (false, 3), (false, 3), (false, 1)] do
    throw <| IO.userError s!"subextractor: unexpected outcomes at k = N: {full}"
  let all := (samplerOutcomes ($ᵗ (Unit → Fin 2) >>= subextractor (acceptRun acceptAll)
    TableTree.node 1 (fun _ _ => ()) (fun _ => 2))).map fun z => (z.1.isSome, z.2)
  unless all = [(true, 2), (true, 2)] do
    throw <| IO.userError s!"subextractor: unexpected outcomes at k = N, all accepted: {all}"

run_cmd liftM edgeCheck

/-! `subextractor_success` applies with a constant index (`Q = 0`) and `k 0 = 2`. -/

example := subextractor_success (acceptRun acceptOffTwo) TableTree.node (n := 1) (fun _ _ => ())
  (fun _ => 2) (fun _ => by decide) 0 (fun _ => ∅) (fun _ => le_rfl)
  (fun _ _ _ _ => rfl)

/-! ## Two rounds -/

/-- The trees found on two entries with two values, every table accepted, the index of round `i`
the entry `i` and `k = (2, 2)`: each tree as its entries, root first, with each table written as
its pair of entries, and the number of runs. The root's children differ from it at entry `0`
(round `0`, the outermost step) and their children differ from them at entry `1` (round `1`).
Rounds nested in the other order, or round `1` reading the index of round `0`, change the entries;
`subextractor_sound` also rules those out. This check adds the order of the children inside the
nested tree, which `TableTree.Accepting` leaves free (`constantIndexCheck` pins it for one step),
and the evaluation itself. -/
def twoRoundCheck : IO Unit := do
  let outcomes := (samplerOutcomes ($ᵗ (Fin 2 → Bool) >>= subextractor (acceptRun fun _ => true)
    TableTree.node 2 (fun i _ => i) (fun _ => 2))).map fun z =>
      (z.1.map fun t => t.entries.map fun e => (e 0, e 1), z.2)
  unless outcomes =
      [(some [(true, true), (true, true), (true, true), (true, false), (false, true), (false, true),
          (false, false)], 4),
        (some [(true, false), (true, false), (true, false), (true, true), (false, false),
          (false, false), (false, true)], 4),
        (some [(false, true), (false, true), (false, true), (false, false), (true, true),
          (true, true), (true, false)], 4),
        (some [(false, false), (false, false), (false, false), (false, true), (true, false),
          (true, false), (true, true)], 4)] do
    throw <| IO.userError s!"subextractor: unexpected two-round outcomes {outcomes}"

run_cmd liftM twoRoundCheck

/-! ## `Accepting` without the common trunk -/

/-- The round-0 index is `1` when entry `1` is set, and the round-1 index is always `1`. The
round-1 index does not determine the round-0 index. -/
@[expose] def twoRoundIndex : Fin 2 → (Fin 2 → Bool) → Fin 2
  | 0 => fun j => if j 1 then 1 else 0
  | 1 => fun _ => 1

/-- A tree of accepted tables for two rounds with two children per node. -/
@[expose] def twoRoundTree : TableTree (Fin 2 → Bool) :=
  .node ![false, false]
    [.node ![false, false] [.leaf ![false, false], .leaf ![false, true]],
     .node ![true, false] [.leaf ![true, false], .leaf ![true, true]]]

/-- The tree is a `(2, 2)`-tree of accepted tables. -/
theorem twoRoundTree_accepting :
    TableTree.Accepting (fun _ => true) 2 twoRoundIndex (fun _ => 2) twoRoundTree := by
  refine ⟨![false, false], _, rfl, rfl, by decide, ?_⟩
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · refine ⟨⟨false, by decide⟩, by decide, ![false, false], _, rfl, rfl, by decide, ?_⟩
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact ⟨⟨false, by decide⟩, by decide, _, rfl, rfl⟩
    · exact ⟨⟨true, by decide⟩, by decide, _, rfl, rfl⟩
  · refine ⟨⟨true, by decide⟩, by decide, ![true, false], _, rfl, rfl, by decide, ?_⟩
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact ⟨⟨false, by decide⟩, by decide, _, rfl, rfl⟩
    · exact ⟨⟨true, by decide⟩, by decide, _, rfl, rfl⟩

/-- The grandchild `![false, true]` has round-0 index `1`, the root `0`: no common trunk. -/
theorem twoRoundTree_not_trunk : ¬ TableTree.Trunk 2 twoRoundIndex twoRoundTree := by
  intro h
  have hmem : ![false, true] ∈ twoRoundTree.entries := by
    rw [twoRoundTree, TableTree.mem_entries_node]
    refine Or.inr ⟨_, List.mem_cons_self, ?_⟩
    rw [TableTree.mem_entries_node]
    refine Or.inr ⟨.leaf ![false, true], by simp, ?_⟩
    simp [TableTree.entries]
  have := h.1 _ hmem
  revert this
  decide

/-! ## The indices of the common trunk under the prefix property -/

/-- The round-0 index is always `0` and the round-1 index always `1`: the round-1 index determines
the round-0 index. -/
@[expose] def prefixIndex : Fin 2 → (Fin 2 → Bool) → Fin 2
  | 0 => fun _ => 0
  | 1 => fun _ => 1

/-- The same tree is a `(2, 2)`-tree of accepted tables for `prefixIndex`. -/
theorem twoRoundTree_accepting_prefix :
    TableTree.Accepting (fun _ => true) 2 prefixIndex (fun _ => 2) twoRoundTree := by
  refine ⟨![false, false], _, rfl, rfl, by decide, ?_⟩
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · refine ⟨⟨false, by decide⟩, by decide, ![false, false], _, rfl, rfl, by decide, ?_⟩
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact ⟨⟨false, by decide⟩, by decide, _, rfl, rfl⟩
    · exact ⟨⟨true, by decide⟩, by decide, _, rfl, rfl⟩
  · refine ⟨⟨true, by decide⟩, by decide, ![true, false], _, rfl, rfl, by decide, ?_⟩
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact ⟨⟨false, by decide⟩, by decide, _, rfl, rfl⟩
    · exact ⟨⟨true, by decide⟩, by decide, _, rfl, rfl⟩

/-- Under `prefixIndex` the tree has the indices of the common trunk. -/
theorem twoRoundTree_trunk : TableTree.Trunk 2 prefixIndex twoRoundTree :=
  TableTree.Accepting.trunk _ prefixIndex _
    (fun i m him _ _ _ => by
      obtain rfl : i = 0 := Fin.ext (by omega)
      rfl)
    _ twoRoundTree_accepting_prefix

/-! ## The lazy subextractor -/

/-- A prover that makes no query; `A` queries the oracle once, at the only key. -/
@[expose] def noQuery : OracleComp (unifSpec + (Unit →ₒ Bool)) Unit := pure ()

/-- Every run is accepted. -/
@[expose] def verdictAll (_ : Unit) (_ : Fin 1 → Bool) : Bool := true

/-- A run is accepted when the oracle answers `true`. -/
@[expose] def verdictTrue (_ : Unit) (cs : Fin 1 → Bool) : Bool := cs 0

/-- The answers in the tree found by the lazy subextractor (root first), and its number of runs. -/
def lazyOutcomes (verdict : Unit → (Fin 1 → Bool) → Bool) (k : ℕ) :
    List (Option (List Bool) × ℕ) :=
  (samplerOutcomes (lazySubextractorTree noQuery (fun _ _ => ()) verdict 1 (fun _ => 0)
    (fun _ => k))).map fun z => (z.1.map fun t => t.entries.map fun e => e.2.1 0, z.2)

/-- With every run accepted and `k 0 = 2`, the tree has both answers; with runs accepted only on
`true`, it never succeeds at `k 0 = 2` and succeeds exactly on `true` at `k 0 = 1`. -/
def lazyCheck : IO Unit := do
  let all := lazyOutcomes verdictAll 2
  unless all = [(some [true, true, false], 2), (some [false, false, true], 2)] do
    throw <| IO.userError s!"lazy subextractor: unexpected outcomes, all accepted: {all}"
  let two := lazyOutcomes verdictTrue 2
  unless two = [(none, 2), (none, 1)] do
    throw <| IO.userError s!"lazy subextractor: unexpected outcomes at k = 2: {two}"
  let one := lazyOutcomes verdictTrue 1
  unless one = [(some [true, true], 1), (none, 1)] do
    throw <| IO.userError s!"lazy subextractor: unexpected outcomes at k = 1: {one}"

run_cmd liftM lazyCheck

end VCVioTest.Subextractor
