/-
Copyright (c) 2024 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma, Quang Dao
-/

module
public import VCVio.Prelude.Core
public import VCVio.OracleComp.Support
public import VCVio.EvalDist.Defs.Support.Failure
public import ToMathlib.Control.OptionT
public import Batteries.Control.OptionT

/-!
# Probabilistic Computations

This file defines `ProbComp α`, the type of probabilistic computations that return a value of
type `α`. It is `OracleComp unifSpec α`: the only oracle takes a query `n : ℕ` and answers with an
element of `Fin (n + 1)`, uniformly at random under the answer distribution
`OracleSpec.UniformAnswerMeasure.unifSpec`. The file also defines the basic samplers and the
notation for choosing a random element of a collection, with lemmas on their `support`, the set
of possible outputs. The samplers are computable, except the selections from a `Finset` and from
a `Multiset`.

## Main definitions

* `ProbComp α`: probabilistic computations returning `α`.
* `ProbComp.uniformFin n`, written `$[0..n]`: a uniform element of `Fin (n + 1)`.
* `ProbComp.uniformRange n m h`, written `$[n⋯m]`: a uniform element of `Fin (m + 1)` with value
  from `n` to `m`.
* `ProbComp.sampleIID k samp`: `k` independent runs of `samp`, as a function `Fin k → α`.
* `ProbComp.HasUniformSelect`, written `$ xs`: random selection from a collection, failing in
  `OptionT ProbComp` when there is nothing to choose. Instances cover `List`, `Array`, `Finset`
  and `Multiset`.
* `ProbComp.HasUniformSelect!`, written `$! xs`: random selection that cannot fail, for
  collections that are nonempty by their type, such as `Vector α (n + 1)`.
* `ProbComp.inductionOn`: induction on a `ProbComp` with the cases `pure x` and `$[0..n] >>= oa`.

## Main statements

* `ProbComp.support_uniformFin`: every element of `Fin (n + 1)` is a possible output of `$[0..n]`.
* `ProbComp.support_uniformRange`: the possible outputs of `$[n⋯m]` are the values from `n`
  to `m`.
* `ProbComp.support_uniformSelectList`: the possible outputs of `$ xs` are the elements of `xs`.
-/

public section


open OracleComp ENNReal

universe u v w

/-- `ProbComp α` is the type of probabilistic computations returning `α`: oracle computations
whose only oracle, `unifSpec`, answers a query `n` with a uniformly random element of
`Fin (n + 1)`. A `ProbComp` can be run with `#eval`; see `OracleComp.runIO`.

The result type lies in any universe: the query index `ℕ` and the answers `Fin (n + 1)` of
`unifSpec` are small, and `OracleComp unifSpec` returns values in every universe. -/
abbrev ProbComp : Type u → Type u := OracleComp.{0, 0, u} unifSpec

namespace ProbComp

/-- Independently sample `k` values from `samp`, returning them as a `Fin k → α`. -/
@[expose]
def sampleIID {α : Type} (k : ℕ) (samp : ProbComp α) : ProbComp (Fin k → α) :=
  Fin.mOfFn k fun _ => samp

section uniformFin

/-- `uniformFin n`, written `$[0..n]`, returns a uniformly random element of `Fin (n + 1)`, that
is a value from `0` to `n`. The range includes `n` so that it is never empty. It is the single
query `n` to `unifSpec`. -/
@[expose]
def uniformFin (n : ℕ) : ProbComp (Fin (n + 1)) :=
  unifSpec.query n

/-- `$[0..n]` is `uniformFin n`, a uniformly random element of `Fin (n + 1)`. -/
notation "$[0.." n "]" => uniformFin n

@[grind =]
lemma uniformFin_def (n : ℕ) : $[0..n] = unifSpec.query n := rfl

@[simp]
lemma support_uniformFin (n : ℕ) :
    support (do $[0..n]) = Set.univ := by simp [uniformFin_def]

/-- Induction on `ProbComp` stated with monad notation. A property holds for every computation
if it holds for the two cases:
* `pure x` for any `x`;
* `$[0..n] >>= oa`, assuming it holds for `oa u` for every `u : Fin (n + 1)`.

If the motive is a `Type` and not a `Prop`, use `OracleComp.construct`. -/
@[elab_as_elim]
protected theorem inductionOn {α} {C : ProbComp α → Prop}
    (pure : (a : α) → C (pure a))
    (query_bind : (n : ℕ) → (mx : Fin (n + 1) → ProbComp α) → (∀ m, C (mx m)) → C ($[0..n] >>= mx))
    (oa : ProbComp α) : C oa :=
  PFunctor.FreeM.induction pure query_bind oa

end uniformFin

section uniformRange

/-- `uniformRange n m h` returns a uniformly random element of `Fin (m + 1)` with value from `n`
to `m`. It requires `h : n < m`, which the notation `$[n⋯m]` tries to prove automatically. -/
@[expose]
def uniformRange (n m : ℕ) (h : n < m) :
    ProbComp (Fin (m + 1)) :=
  (fun ⟨x, hx⟩ => ⟨x + n, by omega⟩) <$> $[0..(m - n)]

/-- Tactic to attempt to prove `uniformRange` decreasing bound, similar to array indexing. -/
syntax (name := uniformRangeTactic) "uniform_range_tactic" : tactic
macro_rules | `(tactic| uniform_range_tactic) => `(tactic | trivial)
macro_rules | `(tactic| uniform_range_tactic) => `(tactic | get_elem_tactic)

/-- Select uniformly from `[n, m]`, proving the bound with `uniform_range_tactic`. -/
notation "$[" n "⋯" m "]" => uniformRange n m (by uniform_range_tactic)

example {m n : ℕ} (h : m < n) : ProbComp ℕ := do
  let x ← $[314⋯31415]; let y ← $[0⋯10] -- Prove by trivial reduction
  let z ← $[m⋯n] -- Use value from hypothesis
  return x + 2 * y

@[simp, grind =]
lemma uniformRange_eq_uniformFin (n : ℕ) (hn : 0 < n) : $[0⋯n] = $[0..n] := rfl

@[simp, grind =]
lemma support_uniformRange (n m : ℕ) (h : n < m) :
    support (uniformRange n m h) =
      Set.Icc (Fin.ofNat (m + 1) n) (Fin.ofNat (m + 1) m) := by
  ext k
  rw [uniformRange, MonadAttach.support_map, support_uniformFin,
    Set.mem_Icc, Fin.ofNat_Icc_iff h]
  simp only [Set.mem_image, Set.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩; dsimp; omega
  · intro hk
    exact ⟨⟨k - n, by omega⟩, Fin.ext (by simp; omega)⟩


end uniformRange

section uniformSelect

/-- The class of collection types `cont` with an operation `uniformSelect`, written `$ xs`, that
chooses a random element of `xs : cont` of type `β` and may fail, as for an empty collection.
Because `β` is an `outParam`, Lean determines the element type from `cont` before synthesizing.
The class imposes no condition that the choice be uniform: it exists to provide the notation. -/
class HasUniformSelect (cont : Type u) (β : outParam Type) where
  /-- Select an element of a collection uniformly at random, failing when there is none to
  choose, as for the empty list. -/
  uniformSelect : cont → OptionT ProbComp β

/-- The version of `HasUniformSelect` that cannot fail, written `$! xs`. It suits collections
that are nonempty by their type, such as `Vector α (n + 1)`. -/
class HasUniformSelect! (cont : Type u) (β : outParam Type) where
  /-- Select an element of a collection uniformly at random, without the possibility of
  failure. -/
  uniformSelect! : cont → ProbComp β

export HasUniformSelect (uniformSelect)
export HasUniformSelect! (uniformSelect!)

/-- `$ xs` is `uniformSelect xs`, a uniformly random element of `xs` that fails when `xs`
offers none. -/
prefix : 75 "$" => uniformSelect
/-- `$! xs` is `uniformSelect! xs`, a uniformly random element of a collection `xs` that is
nonempty by construction. -/
prefix : 75 "$!" => uniformSelect!

variable {cont : Type u} {β : Type}

/-- A selection that cannot fail also gives one that may fail, by `OptionT.lift`. -/
instance hasUniformSelect_of_hasUniformSelect!
    [h : HasUniformSelect! cont β] : HasUniformSelect cont β where
  uniformSelect cont := OptionT.lift ($! cont)

-- TODO: consider making the other direction the `simp` direction when possible.
/-- Lifting `$! xs` into `OptionT ProbComp` gives `$ xs` under the instance
`ProbComp.hasUniformSelect_of_hasUniformSelect!`. -/
@[simp, grind =] lemma liftM_uniformSelect! [HasUniformSelect! cont β]
    (xs : cont) : (liftM ($! xs) : OptionT ProbComp β) = $ xs := by
  simp [OptionT.liftM_def]; rfl

lemma uniformSelect_eq_liftM_uniformSelect! [HasUniformSelect! cont β]
    (xs : cont) : ($ xs : OptionT ProbComp β) = liftM ($! xs) := by grind

end uniformSelect

section uniformSelectList

/-- Select a random element of a list by indexing it with a uniform value. An empty list fails
instead of returning a default value. For this reason selecting from a vector is often
preferable: its type proves that it has an element, and the empty case does not arise. -/
instance hasUniformSelectList (α : Type) :
    HasUniformSelect (List α) α where
  uniformSelect
    | [] => failure
    | x :: xs => ((x :: xs)[·]) <$> $[0..xs.length]

variable {α : Type} (xs : List α)

lemma uniformSelectList_def : $ xs = match xs with
  | [] => failure
  | x :: xs => ((x :: xs)[·]) <$> $[0..xs.length] := rfl

@[simp, grind =]
lemma uniformSelectList_nil : $ ([] : List α) = failure := rfl

@[grind =]
lemma uniformSelectList_cons (x : α) (xs : List α) :
    $ (x :: xs) = ((x :: xs)[·]) <$> $[0..xs.length] := rfl

@[simp, grind =]
lemma support_uniformSelectList (xs : List α) :
    support ($ xs) = {x | x ∈ xs} := match xs with
  | [] => by simp
  | x :: xs => by simp [uniformSelectList_cons, Set.ext_iff, Fin.exists_iff,
      - List.mem_cons, List.mem_iff_getElem]

end uniformSelectList

section uniformSelectVector

/-- Select a random element from a vector by indexing into it with a uniform value. -/
instance hasUniformSelectVector (α : Type) (n : ℕ) :
    HasUniformSelect! (Vector α (n + 1)) α where
  uniformSelect! xs := (xs[·]) <$> $[0..n]

variable {α : Type} {n : ℕ} (xs : Vector α (n + 1))

lemma uniformSelectVector_def : $! xs = (xs[·]) <$> $[0..n] := rfl

@[simp, grind =]
lemma support_uniformSelectVector : support ($! xs) = {x | x ∈ xs.toList} := by
  ext x
  simp [uniformSelectVector_def, Vector.mem_iff_getElem, Fin.exists_iff]

end uniformSelectVector

section uniformSelectListVector

/-- Select a random element of a `List.Vector α (n + 1)` by indexing it with a uniform value. -/
instance hasUniformSelectListVector (α : Type) (n : ℕ) :
    HasUniformSelect! (List.Vector α (n + 1)) α where
  uniformSelect! xs := (xs[·]) <$> $[0..n]

variable {α : Type} {n : ℕ} (xs : List.Vector α (n + 1))

lemma uniformSelectListVector_def : $! xs = (xs[·]) <$> $[0..n] := rfl

end uniformSelectListVector

section uniformSelectFinset

/-- Choose a random element of a finite set by converting it to a list and choosing from that.
This is noncomputable because there is no canonical order for the resulting list. Avoid it when
possible. -/
noncomputable instance hasUniformSelectFinset (α : Type) :
    HasUniformSelect (Finset α) α where
  uniformSelect s := $ s.toList

variable {α : Type} (s : Finset α)

lemma uniformSelectFinset_def : $ s = $ s.toList := rfl

@[simp, grind =]
lemma support_uniformSelectFinset :
    support ($ s) = if s.Nonempty then ↑s else ∅ := by
  aesop (add norm uniformSelectFinset_def)

end uniformSelectFinset

section uniformSelectArray

/-- Select a random element of an array by indexing it with a uniform value. An empty array
fails. -/
instance hasUniformSelectArray (α : Type _) : HasUniformSelect (Array α) α where
  uniformSelect xs := if h : xs.size = 0 then failure else do
    let u ← $[0..xs.size-1]
    return xs[u] -- Note the in-index bound here relies on `h`.

variable {α : Type} (xs : Array α)

lemma uniformSelectArray_def :
    ($ xs : OptionT ProbComp α) =
      if h : xs.size = 0 then failure else do
        let u ← $[0..xs.size-1]
        return xs[u] := rfl

@[simp, grind =]
lemma uniformSelectArray_empty : ($ (#[] : Array α) : OptionT ProbComp α) = failure := rfl

@[simp, grind =]
lemma support_uniformSelectArray : support ($ xs) = {x | x ∈ xs} := by
  ext x
  rcases Nat.eq_zero_or_pos xs.size with h | h
  · simp [Array.size_eq_zero_iff.mp h]
  · rw [uniformSelectArray_def, dite_eq_right h.ne']
    simp [Array.mem_iff_getElem, Fin.exists_iff, eq_comm, Nat.sub_add_cancel h]

end uniformSelectArray

section uniformSelectMultiset

/-- Choose a random element from a multiset, by converting to a list and choosing from that.
This is noncomputable as the underlying list is only canonical up to permutation; for any
fixed `Multiset.toList` representative each element is sampled with weight equal to its
multiplicity. -/
noncomputable instance hasUniformSelectMultiset (α : Type) :
    HasUniformSelect (Multiset α) α where
  uniformSelect s := $ s.toList

variable {α : Type} (s : Multiset α)

lemma uniformSelectMultiset_def : ($ s : OptionT ProbComp α) = $ s.toList := rfl

@[simp, grind =]
lemma support_uniformSelectMultiset :
    support ($ s) = {x | x ∈ s} := by
  ext x; simp [uniformSelectMultiset_def, Multiset.mem_toList]

end uniformSelectMultiset

end ProbComp

section coinSpec
-- NOTE: This treats `coin` as essentially part of `ProbComp`, but it is more general.
-- In particular we can have a separate theory of bounded uniform selection using only coins.

@[simp, grind =]
lemma support_coin : support coin = {true, false} := by aesop

end coinSpec
