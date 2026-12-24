/-
Copyright (c) 2024 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
public import VCVio.OracleComp.OracleComp
public import ToMathlib.Control.Monad.Fold

/-!
# Repeated oracle computations

`OracleComp.replicate n oa` runs the computation `oa` a total of `n` times and returns the `n`
outputs as a list, in the order of the runs. Each run makes its own queries. `replicateTR` is
the same computation written as a tail-recursive traversal of `List.replicateTR n ()`.

## Main definitions

* `OracleComp.replicate n oa`: run `oa` `n` times and collect the outputs in a list.
* `OracleComp.replicateTR n oa`: the tail-recursive form of `replicate`.

## Main statements

* `OracleComp.replicate_succ_bind`: `replicate (n + 1) oa` runs `oa`, then `replicate n oa`,
  and conses the first output onto the list.
* `OracleComp.map_ofFn_mOfFn_const`: a tuple of `n` runs, read as a list, is `replicate n oa`.
* `OracleComp.replicateTR_eq_replicate`: the two forms are equal.
-/

public section

open OracleSpec

universe u v w

namespace OracleComp

/-- Run the computation `oa` repeatedly `n` times to get a list of `n` results. -/
@[expose]
def replicate {ι} {spec : OracleSpec ι} {α : Type v}
    (n : ℕ) (oa : OracleComp spec α) : OracleComp spec (List α) :=
  match n with
  | 0 => pure []
  | n + 1 => do
      let x ← oa
      let xs ← replicate n oa
      pure (x :: xs)

/-- Tail-recursive variant of `replicate`, running `oa` for each entry of a length-`n` list
built by `List.replicateTR`. Agrees with `replicate` via `replicateTR_eq_replicate`. -/
@[expose]
def replicateTR {ι} {spec : OracleSpec ι} {α : Type v}
    (n : ℕ) (oa : OracleComp spec α) : OracleComp spec (List α) :=
  (List.replicateTR n ()).mapM fun () => oa

variable {ι} {spec : OracleSpec ι} {α β : Type v}
  (oa : OracleComp spec α) (n : ℕ)

@[simp, grind =]
lemma replicate_zero : replicate 0 oa = return [] := rfl

@[simp, grind =]
lemma replicateTR_zero : replicateTR 0 oa = return [] := rfl

/-- Bind-style unfolding of `replicate`, convenient for program-logic proofs. -/
@[simp, grind =]
lemma replicate_succ_bind :
    replicate (n + 1) oa = (do
      let x ← oa
      let xs ← replicate n oa
      pure (x :: xs)) := rfl

/-- Reading a tuple of `n` runs of `oa` as a list gives `replicate n oa`, with the same queries in
the same order. -/
theorem map_ofFn_mOfFn_const :
    List.ofFn <$> Fin.mOfFn n (fun _ => oa) = replicate n oa := by
  induction n with
  | zero => simp [Fin.mOfFn]
  | succ n ih =>
    rw [replicate_succ_bind, ← ih]
    simp only [Fin.mOfFn, map_bind, map_pure, bind_map_left, List.ofFn_succ, Fin.cons_zero,
      Fin.cons_succ]

/-- The tail-recursive `replicateTR` agrees with the recursive `replicate`. The
`@[simp]` annotation lets every later proof about `replicateTR` reduce to the
recursive form automatically. -/
@[simp, grind =]
lemma replicateTR_eq_replicate : replicateTR n oa = replicate n oa := by
  simp only [replicateTR, ← List.replicate_eq_replicateTR]
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate, List.mapM_cons, ih]

lemma replicate_succ : replicate (n + 1) oa = List.cons <$> oa <*> replicate n oa := by
  simp [replicate_succ_bind, monad_norm, Function.comp]

@[simp, grind =]
lemma replicate_pure (x : α) :
    (pure x : OracleComp spec α).replicate n = pure (List.replicate n x) := by
  induction n with
  | zero => rfl
  | succ n hn => simp [hn, List.replicate]

end OracleComp
