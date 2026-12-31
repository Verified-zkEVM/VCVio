/-
Copyright (c) 2025 Quang Dao, 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Devon Tuma
-/

module
public import Mathlib.Data.DFinsupp.BigOperators
public import Mathlib.Data.FinEnum
public import Mathlib.Algebra.Order.Ring.NNRat
public import Mathlib.Data.NNRat.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Std.Data.HashMap.Lemmas

/-!
# Probability mass functions with finite support and non-negative rational weights

Finite rational distributions provide executable semantics for computations with finite
oracle specifications.

## Design

We use a two-layer approach:

* `FinRatPMF.Raw α` is an array-based representation storing pairs `(a, p)` of outcomes and
  probabilities. It has a computable `Monad` and `LawfulMonad` instance but non-canonical equality:
  two values representing the same distribution may differ in array order or duplicate entries.

* `FinRatPMF α` is the quotient of `FinRatPMF.Raw α` by distributional equality (`SameDist`).
  It has canonical equality (two values are equal iff they define the same distribution) and a
  `LawfulMonad` instance (necessarily `noncomputable` since `bind` must extract from the quotient).

For computation, use `FinRatPMF.Raw`. For reasoning about distributional equality, use `FinRatPMF`.
Their measure interpretation is provided in `ToMathlib.ProbabilityTheory.FinRatPMF.Measure`.
-/

public section

universe u

namespace FinRatPMF

/-! ## Raw representation -/

/-- Raw probability mass function with finite support and non-negative rational weights.

Stores an array of `(outcome, weight)` pairs whose weights sum to `1`. This representation is
computable but not canonical: many different `FinRatPMF.Raw` values can represent the same
probability distribution. -/
structure Raw (α : Type u) : Type u where
  /-- The `(outcome, weight)` entries, possibly with repeated outcomes and zero weights. -/
  data : Array (α × ℚ≥0)
  sum_eq_one : (data.toList.map Prod.snd).sum = 1

namespace Raw

variable {α β γ : Type u}

/-- View the raw array representation as a list, which is convenient for proofs. -/
@[expose]
def toList (p : Raw α) : List (α × ℚ≥0) := p.data.toList

/-- The total weight that the entry list `l` assigns to `x`: the sum of the weights of all entries
with outcome `x`. -/
@[expose]
def probOfList [DecidableEq α] (l : List (α × ℚ≥0)) (x : α) : ℚ≥0 :=
  (l.filter (fun a => a.1 = x) |>.map Prod.snd).sum

/-- The outcomes carried by entries of `l` with nonzero weight. -/
@[expose]
def supportOfList [DecidableEq α] (l : List (α × ℚ≥0)) : Finset α :=
  (l.filter (fun a => a.2 ≠ 0)).map Prod.fst |>.toFinset

private lemma probOfList_cons [DecidableEq α] (a : α × ℚ≥0) (l : List (α × ℚ≥0)) (x : α) :
    probOfList (a :: l) x = (if a.1 = x then a.2 else 0) + probOfList l x := by
  by_cases h : a.1 = x <;> simp [probOfList, h]

private lemma probOfList_append [DecidableEq α] (l₁ l₂ : List (α × ℚ≥0)) (x : α) :
    probOfList (l₁ ++ l₂) x = probOfList l₁ x + probOfList l₂ x := by
  simp [probOfList]

private lemma mem_supportOfList_iff [DecidableEq α] (l : List (α × ℚ≥0)) (x : α) :
    x ∈ supportOfList l ↔ probOfList l x ≠ 0 := by
  simp [supportOfList, probOfList, List.sum_eq_zero_iff, and_comm]

/-- A weighted sum over the entries of `l` can be taken outcome by outcome over any finite set that
contains the outcomes of nonzero weight. -/
private lemma sum_probOfList_mul [DecidableEq α] {s : Finset α} (w : α → ℚ≥0)
    {l : List (α × ℚ≥0)} (h : ∀ a ∈ l, a.2 ≠ 0 → a.1 ∈ s) :
    ∑ x ∈ s, probOfList l x * w x = (l.map fun a => a.2 * w a.1).sum := by
  induction l with
  | nil => simp [probOfList]
  | cons a l ih =>
    rw [List.forall_mem_cons] at h
    simp only [probOfList_cons, add_mul, Finset.sum_add_distrib, ih h.2, List.map_cons,
      List.sum_cons, ite_mul, zero_mul, Finset.sum_ite_eq, add_left_inj]
    split_ifs with ha
    · rfl
    · simp [not_ne_iff.mp (mt h.1 ha)]

private lemma mem_supportOfList_of_mem [DecidableEq α] {l : List (α × ℚ≥0)} :
    ∀ a ∈ l, a.2 ≠ 0 → a.1 ∈ supportOfList l := fun a ha h => by
  simpa [supportOfList] using ⟨a.2, ha, h⟩

private lemma sum_probOfList [DecidableEq α] (l : List (α × ℚ≥0)) :
    ∑ x ∈ supportOfList l, probOfList l x = (l.map Prod.snd).sum := by
  simpa using sum_probOfList_mul (fun _ => 1) (mem_supportOfList_of_mem (l := l))

@[ext] lemma ext {p q : Raw α} (h : p.data = q.data) : p = q := by
  cases p
  cases h
  rfl

lemma ext_toList {p q : Raw α} (h : p.toList = q.toList) : p = q :=
  ext (Array.toList_inj.mp h)

/-! ### Bind sum auxiliary lemma -/

private lemma bind_sum_aux (l : List (α × ℚ≥0)) (g : α → Raw β) :
    ((l.flatMap (fun (a, p) => (g a).toList.map (fun (b, q) => (b, p * q)))).map Prod.snd).sum
    = (l.map (fun (a, p) => p * ((g a).toList.map Prod.snd).sum)).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih => simp [ih, Function.comp_def, List.sum_map_mul_left]

/-! ### Monad operations -/

/-- The point mass at `a`: the single entry `(a, 1)`. -/
@[expose]
protected def pure (a : α) : Raw α := ⟨#[(a, 1)], by simp⟩

instance [Inhabited α] : Inhabited (Raw α) where
  default := Raw.pure default

instance [Repr α] : Repr (Raw α) where
  reprPrec p _ := repr (p.toList.map fun (a, q) => (reprStr a, (q : ℚ)))

instance [Repr α] : ToString (Raw α) where
  toString p := reprStr (p.toList.map fun (a, q) => (reprStr a, (q : ℚ)))

/-- Sequence `f` with the continuation `g`: each entry `(a, p)` of `f` contributes the entries of
`g a` with their weights multiplied by `p`. -/
@[expose]
protected def bind (f : Raw α) (g : α → Raw β) : Raw β :=
  ⟨(f.toList.flatMap (fun (a, p) => (g a).toList.map (fun (b, q) => (b, p * q)))).toArray, by
    rw [List.toList_toArray, bind_sum_aux]
    simp [Raw.toList, Raw.sum_eq_one]⟩

instance : Monad Raw where
  pure := Raw.pure
  bind := Raw.bind

@[simp] lemma pure_toList (a : α) :
    (Pure.pure a : Raw α).toList = [(a, 1)] := rfl

@[simp] lemma bind_toList (f : Raw α) (g : α → Raw β) :
    (f >>= g).toList =
      f.toList.flatMap (fun (a, p) => (g a).toList.map (fun (b, q) => (b, p * q))) :=
  List.toList_toArray

instance : LawfulMonad Raw := LawfulMonad.mk'
  (id_map := fun x => ext_toList (by simp [Functor.map, Raw.bind, Raw.pure, Raw.toList]))
  (pure_bind := fun x f => ext_toList (by simp))
  (bind_assoc := fun m f g => ext_toList (by
    simp [List.flatMap_assoc, List.map_flatMap, List.flatMap_map, Function.comp_def, mul_assoc]))
  (bind_pure_comp := fun _ _ => rfl)

/-- Uniform distribution over a nonempty list, treating repeated entries as repeated tickets. -/
@[expose]
protected def uniformList (l : List α) (hl : l ≠ []) : Raw α :=
  let w : ℚ≥0 := (l.length : ℚ≥0)⁻¹
  ⟨(l.map fun a => (a, w)).toArray, by
    simpa [w, Function.comp_def] using mul_inv_cancel₀ (a := (l.length : ℚ≥0)) (by simpa using hl)⟩

/-- Uniform distribution over a finite inhabited type. -/
@[expose]
protected def uniform [FinEnum α] [Inhabited α] : Raw α :=
  Raw.uniformList (FinEnum.toList α) <| List.ne_nil_of_mem (FinEnum.mem_toList default)

/-- Fair coin. -/
@[expose]
protected def coin : Raw Bool :=
  Raw.uniformList [true, false] (by simp)

/-- Bernoulli distribution with probability `p` of `true`. -/
@[expose]
protected def bernoulli (p : ℚ≥0) (hp : p ≤ 1) : Raw Bool :=
  ⟨#[(true, p), (false, 1 - p)], by
    simp [add_tsub_cancel_of_le hp]⟩

/-! ### Probability and support -/

/-- The probability assigned to `x` by the raw PMF: sum of weights for all entries with key `x`. -/
@[expose]
def prob [DecidableEq α] (p : Raw α) (x : α) : ℚ≥0 :=
  probOfList p.toList x

/-- `prob` is independent of the `DecidableEq` instance, since `decide (a = b)` gives the same
`Bool` for any `Decidable` instance on the same `Prop`. -/
lemma prob_eq_prob (inst1 inst2 : DecidableEq α) (p : Raw α) (x : α) :
    @prob _ inst1 p x = @prob _ inst2 p x := by
  rw [Subsingleton.elim inst1 inst2]

/-- The finite support: the outcomes that some entry of the array gives a nonzero weight. -/
@[expose]
def support [DecidableEq α] (p : Raw α) : Finset α :=
  supportOfList p.toList

lemma prob_eq_zero_of_not_mem_support [DecidableEq α] (p : Raw α) {x : α}
    (hx : x ∉ p.support) : p.prob x = 0 :=
  not_not.mp (mt (mem_supportOfList_iff p.toList x).mpr hx)

lemma mem_support_iff [DecidableEq α] (p : Raw α) (x : α) :
    x ∈ p.support ↔ p.prob x ≠ 0 :=
  mem_supportOfList_iff p.toList x

/-- Sum of `prob` over the support recovers the total weight. -/
lemma sum_prob_eq_sum [DecidableEq α] (p : Raw α) :
    p.support.sum p.prob = (p.toList.map Prod.snd).sum :=
  sum_probOfList p.toList

lemma sum_prob_eq_one [DecidableEq α] (p : Raw α) : p.support.sum p.prob = 1 :=
  (sum_prob_eq_sum p).trans p.sum_eq_one

@[simp] lemma prob_pure [DecidableEq α] (a x : α) :
    (pure a : Raw α).prob x = if x = a then 1 else 0 := by
  rw [prob, pure_toList, probOfList_cons]
  simp [probOfList, eq_comm]

@[simp] lemma support_pure [DecidableEq α] (a : α) :
    (pure a : Raw α).support = {a} := by
  ext x
  simp [mem_support_iff]

private lemma probOfList_map_const [DecidableEq α] {l : List α} (hl : l.Nodup) (w : ℚ≥0) (x : α) :
    probOfList (l.map fun a => (a, w)) x = if x ∈ l then w else 0 := by
  induction l with
  | nil => simp [probOfList]
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, probOfList_cons, ih hl.2]
    obtain rfl | h := eq_or_ne a x
    · simp [hl.1]
    · simp [h, h.symm]

/-- Point probabilities for `uniformList` on a duplicate-free list. -/
lemma prob_uniformList_of_nodup [DecidableEq α] {l : List α} (hl : l ≠ []) (hnd : l.Nodup)
    (x : α) :
    (Raw.uniformList l hl).prob x = if x ∈ l then (l.length : ℚ≥0)⁻¹ else 0 :=
  probOfList_map_const hnd _ x

/-- Uniform distributions over duplicate-free lists have support exactly the listed elements. -/
lemma support_uniformList_of_nodup [DecidableEq α] {l : List α} (hl : l ≠ []) (hnd : l.Nodup) :
    (Raw.uniformList l hl).support = l.toFinset := by
  ext x
  simp [mem_support_iff, prob_uniformList_of_nodup hl hnd, hl]

/-- Point probabilities of `Raw.uniform`. -/
@[simp] lemma prob_uniform [FinEnum α] [Inhabited α] (x : α) :
    (Raw.uniform (α := α)).prob x = (Fintype.card α : ℚ≥0)⁻¹ := by
  rw [Raw.uniform, prob_uniformList_of_nodup _ FinEnum.nodup_toList,
    ite_eq_left (FinEnum.mem_toList x)]
  congr 1

/-- `Raw.uniform` has full finite support. -/
@[simp] lemma support_uniform [DecidableEq α] [FinEnum α] [Inhabited α] :
    (Raw.uniform (α := α)).support = Finset.univ := by
  ext x
  rw [mem_support_iff, prob_eq_prob inferInstance FinEnum.decEq, prob_uniform]
  simp

/-- Point probabilities of `Raw.coin`. -/
@[simp] lemma prob_coin (b : Bool) : Raw.coin.prob b = 2⁻¹ := by
  simpa [Raw.coin] using prob_uniformList_of_nodup (l := [true, false]) (by simp) (by simp) b

@[simp] lemma support_coin : Raw.coin.support = {true, false} := by
  simpa [Raw.coin] using support_uniformList_of_nodup (l := [true, false]) (by simp) (by simp)

@[simp] lemma prob_bernoulli_true (p : ℚ≥0) (hp : p ≤ 1) :
    (Raw.bernoulli p hp).prob true = p := by
  simp [Raw.bernoulli, prob, probOfList, toList]

@[simp] lemma prob_bernoulli_false (p : ℚ≥0) (hp : p ≤ 1) :
    (Raw.bernoulli p hp).prob false = 1 - p := by
  simp [Raw.bernoulli, prob, probOfList, toList]

lemma prob_le_one [DecidableEq α] (p : Raw α) (x : α) : p.prob x ≤ 1 := by
  by_cases hx : x ∈ p.support
  · exact (Finset.single_le_sum (fun _ _ => zero_le) hx).trans_eq (sum_prob_eq_one p)
  · simp [prob_eq_zero_of_not_mem_support p hx]

private lemma probOfList_map_mul [DecidableEq α] (l : List (α × ℚ≥0)) (p : ℚ≥0) (x : α) :
    probOfList (l.map fun (a, q) => (a, p * q)) x = p * probOfList l x := by
  induction l with
  | nil => simp [probOfList]
  | cons a l ih => simp [probOfList_cons, ih, mul_add]

private lemma probOfList_bind_eq_sum [DecidableEq β]
    (l : List (α × ℚ≥0)) (g : α → Raw β) (y : β) :
    probOfList (l.flatMap (fun (a, p) => (g a).toList.map (fun (b, q) => (b, p * q)))) y =
      (l.map (fun (a, p) => p * (g a).prob y)).sum := by
  induction l with
  | nil => simp [probOfList]
  | cons hd tl ih =>
    rw [List.flatMap_cons, probOfList_append, ih, probOfList_map_mul]
    simp [Raw.prob, Raw.toList]

@[simp] lemma prob_bind [DecidableEq α] [DecidableEq β] (m : Raw α) (f : α → Raw β) (y : β) :
    (m >>= f).prob y = m.support.sum (fun a => m.prob a * (f a).prob y) := by
  rw [prob, bind_toList, probOfList_bind_eq_sum]
  exact (sum_probOfList_mul (fun a => (f a).prob y) mem_supportOfList_of_mem).symm

lemma mem_support_bind_iff [DecidableEq α] [DecidableEq β] (m : Raw α) (f : α → Raw β) (y : β) :
    y ∈ (m >>= f).support ↔ ∃ x ∈ m.support, y ∈ (f x).support := by
  simp [mem_support_iff, Finset.sum_eq_zero_iff]

@[simp] lemma support_bind [DecidableEq α] [DecidableEq β] (m : Raw α) (f : α → Raw β) :
    (m >>= f).support = m.support.biUnion (fun x => (f x).support) := by
  ext y
  simp [mem_support_bind_iff]

/-- Add the weight of the entry `a` to the accumulated weight of its outcome in `m`. -/
@[expose]
def addWeight [BEq α] [Hashable α] (m : Std.HashMap α ℚ≥0) (a : α × ℚ≥0) :
    Std.HashMap α ℚ≥0 :=
  m.insert a.1 (m.getD a.1 0 + a.2)

/-- The hash map sending each outcome in `xs` to the total weight of its entries. -/
@[expose]
def accumulateWeights [BEq α] [Hashable α] (xs : Array (α × ℚ≥0)) :
    Std.HashMap α ℚ≥0 :=
  xs.foldl addWeight {}

private lemma getD_foldl_addWeight_eq_probOfList [DecidableEq α] [BEq α] [Hashable α]
    [LawfulBEq α] [LawfulHashable α] (l : List (α × ℚ≥0)) (m : Std.HashMap α ℚ≥0) (x : α) :
    (l.foldl addWeight m).getD x 0 = m.getD x 0 + probOfList l x := by
  induction l generalizing m with
  | nil => simp [probOfList]
  | cons a l ih =>
    rw [List.foldl_cons, ih, addWeight, Std.HashMap.getD_insert, probOfList_cons, ← add_assoc]
    by_cases h : a.1 = x <;> simp [h]

private lemma getD_accumulateWeights_eq_prob [DecidableEq α] [BEq α] [Hashable α]
    [LawfulBEq α] [LawfulHashable α] (xs : Array (α × ℚ≥0)) (x : α) :
    (accumulateWeights xs).getD x 0 = probOfList xs.toList x := by
  simp [accumulateWeights, ← Array.foldl_toList, getD_foldl_addWeight_eq_probOfList]

private lemma probOfList_eq_zero [DecidableEq α] {l : List (α × ℚ≥0)} {x : α}
    (h : ∀ a ∈ l, a.1 ≠ x) : probOfList l x = 0 := by
  rw [probOfList, List.filter_eq_nil_iff.mpr (by simpa using h)]
  rfl

private lemma probOfList_eq_of_mem [DecidableEq α] {l : List (α × ℚ≥0)} {x : α} {q : ℚ≥0}
    (hl : l.Pairwise fun a b => a.1 ≠ b.1) (h : (x, q) ∈ l) : probOfList l x = q := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [List.pairwise_cons] at hl
    rw [probOfList_cons]
    rcases List.mem_cons.mp h with rfl | h
    · simp [probOfList_eq_zero fun b hb => (hl.1 b hb).symm]
    · simp [hl.1 _ h, ih hl.2 h]

private lemma probOfList_toList_eq_getD [DecidableEq α] [BEq α] [Hashable α]
    [LawfulBEq α] [LawfulHashable α] (m : Std.HashMap α ℚ≥0) (x : α) :
    probOfList m.toList x = m.getD x 0 := by
  rw [Std.HashMap.getD_eq_getD_getElem?]
  cases h : m[x]? with
  | none =>
    refine probOfList_eq_zero fun a ha hax => ?_
    simp [← hax, Std.HashMap.mem_toList_iff_getElem?_eq_some.mp ha] at h
  | some q =>
    refine probOfList_eq_of_mem (Std.HashMap.distinct_keys_toList.imp ?_)
      (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr h)
    simp

/-- The hash map sending each outcome of positive probability under `p` to that probability. -/
@[expose]
def normalizeMap [BEq α] [Hashable α] (p : Raw α) :
    Std.HashMap α ℚ≥0 :=
  (accumulateWeights p.data).filter (fun _ q => q ≠ 0)

private lemma probOfNormalizeMap_eq_prob [DecidableEq α] [BEq α] [Hashable α]
    [LawfulBEq α] [LawfulHashable α] (p : Raw α) (x : α) :
    probOfList (normalizeMap p).toList x = p.prob x := by
  rw [probOfList_toList_eq_getD, normalizeMap, Std.HashMap.getD_filter', prob, toList,
    ← getD_accumulateWeights_eq_prob, Std.HashMap.getD_eq_getD_getElem?]
  cases (accumulateWeights p.data)[x]? with
  | none => rfl
  | some q => by_cases hq : q = 0 <;> simp [Option.filter_some, hq]

/-- Merge duplicate outcomes and discard zero-weight entries. This implementation is linear in the
number of raw entries up to hash-map operations, so it avoids the repeated `support/prob` rescans
that would make normalization quadratic. -/
@[expose]
protected def normalize [DecidableEq α] [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α]
    (p : Raw α) : Raw α :=
  ⟨(normalizeMap p).toList.toArray, by
    have h : probOfList (normalizeMap p).toList = p.prob :=
      funext (probOfNormalizeMap_eq_prob p)
    have hs : supportOfList (normalizeMap p).toList = p.support := by
      ext x
      rw [mem_supportOfList_iff, h, mem_support_iff]
    rw [List.toList_toArray, ← sum_probOfList, hs, h, sum_prob_eq_one]⟩

@[simp] lemma normalize_toList [DecidableEq α] [BEq α] [Hashable α] [LawfulBEq α]
    [LawfulHashable α] (p : Raw α) :
    p.normalize.toList = (normalizeMap p).toList :=
  List.toList_toArray

@[simp] lemma prob_normalize [DecidableEq α] [BEq α] [Hashable α] [LawfulBEq α]
    [LawfulHashable α] (p : Raw α) (x : α) :
    p.normalize.prob x = p.prob x := by
  rw [prob, normalize_toList, probOfNormalizeMap_eq_prob]

@[simp] lemma support_normalize [DecidableEq α] [BEq α] [Hashable α] [LawfulBEq α]
    [LawfulHashable α] (p : Raw α) :
    p.normalize.support = p.support := by
  ext x
  simp [mem_support_iff]

end Raw

/-! ## Distributional equality and quotient -/

variable {α β γ : Type u}

/-- Two raw PMFs represent the same distribution if they assign the same probability to every
outcome. Uses classical decidable equality since this is a `Prop`. -/
@[expose]
def SameDist (p q : Raw α) : Prop :=
  ∀ x : α, @Raw.prob _ (Classical.decEq _) p x =
            @Raw.prob _ (Classical.decEq _) q x

lemma SameDist.refl (p : Raw α) : SameDist p p := fun _ => rfl

lemma SameDist.symm {p q : Raw α} (h : SameDist p q) : SameDist q p :=
  fun x => (h x).symm

lemma SameDist.trans {p q r : Raw α} (hpq : SameDist p q) (hqr : SameDist q r) :
    SameDist p r :=
  fun x => (hpq x).trans (hqr x)

lemma SameDist.prob_eq [DecidableEq α] {p q : Raw α} (h : SameDist p q) (x : α) :
    p.prob x = q.prob x := by
  simpa only [Raw.prob_eq_prob (Classical.decEq _) inferInstance] using h x

private lemma SameDist.of_prob_eq [DecidableEq α] {p q : Raw α} (h : ∀ x, p.prob x = q.prob x) :
    SameDist p q := fun x => by
  simpa only [Raw.prob_eq_prob (Classical.decEq _) inferInstance] using h x

lemma SameDist.support_eq [DecidableEq α] {p q : Raw α} (h : SameDist p q) :
    p.support = q.support := by
  ext x
  rw [Raw.mem_support_iff, Raw.mem_support_iff, h.prob_eq x]

lemma SameDist.bind_congr {p q : Raw α}
    {f g : α → Raw β} (hpq : SameDist p q) (hfg : ∀ x, SameDist (f x) (g x)) :
    SameDist (p >>= f) (q >>= g) := by
  classical
  refine .of_prob_eq fun y => ?_
  rw [Raw.prob_bind, Raw.prob_bind, hpq.support_eq]
  exact Finset.sum_congr rfl fun x _ => by rw [hpq.prob_eq x, (hfg x).prob_eq y]

lemma SameDist.map_congr {p q : Raw α}
    (hpq : SameDist p q) (f : α → β) :
    SameDist (f <$> p) (f <$> q) := by
  simpa only [← bind_pure_comp] using hpq.bind_congr fun x => .refl (pure (f x))

instance : IsEquiv (Raw α) SameDist where
  refl := SameDist.refl
  symm := @SameDist.symm _
  trans := @SameDist.trans _

instance Raw.instSetoid : Setoid (Raw α) where
  r := SameDist
  iseqv := ⟨SameDist.refl, SameDist.symm, SameDist.trans⟩

namespace Raw

lemma sameDist_normalize [DecidableEq α] [BEq α] [Hashable α] [LawfulBEq α]
    [LawfulHashable α] (p : Raw α) : SameDist p p.normalize :=
  .of_prob_eq fun x => (prob_normalize p x).symm

lemma sameDist_normalize_normalize [DecidableEq α] [BEq α] [Hashable α] [LawfulBEq α]
    [LawfulHashable α] (p : Raw α) : SameDist p.normalize.normalize p.normalize :=
  (sameDist_normalize p.normalize).symm

end Raw

end FinRatPMF

/-- Probability mass function with finite support and rational weights, with canonical equality.

Defined as the quotient of `FinRatPMF.Raw` by distributional equality. Two values are equal iff
they assign the same probability to every outcome. -/
@[expose]
def FinRatPMF (α : Type u) : Type u := Quotient (α := FinRatPMF.Raw α) inferInstance

namespace FinRatPMF

variable {α β γ : Type u}

/-- Construct from a raw PMF. -/
@[expose]
def mk (p : Raw α) : FinRatPMF α := Quotient.mk _ p

/-- `FinRatPMF` equality is distributional equality. -/
lemma eq_iff {p q : Raw α} : mk p = mk q ↔ SameDist p q :=
  Quotient.eq

/-! ### Monad operations -/

/-- `bind` lifts `Raw.bind` across the quotient in the first argument. The codomain remains
noncomputable because the Kleisli function returns quotient values, so we still choose a raw
representative for each branch. -/
noncomputable instance : Monad FinRatPMF where
  pure a := mk (Raw.pure a)
  bind ma f := Quotient.liftOn ma
    (fun p => mk (Raw.bind p (fun a => Quotient.out (f a))))
    fun _ _ hpq => Quotient.sound (SameDist.bind_congr hpq fun a => .refl (Quotient.out (f a)))

lemma bind_eq_out (ma : FinRatPMF α) (f : α → FinRatPMF β) :
    ma >>= f = mk (Raw.bind (Quotient.out ma) (fun a => Quotient.out (f a))) := by
  conv_lhs => rw [← Quotient.out_eq ma]
  rfl

/-- Binding a raw quotient value chooses a representative for each continuation. -/
lemma bind_mk (p : Raw α) (f : α → FinRatPMF β) :
    (mk p >>= f) = mk (Raw.bind p (fun a => Quotient.out (f a))) := rfl

/-- Choosing a representative and forming its distribution recovers the quotient value. -/
@[simp] lemma mk_out (p : FinRatPMF α) : mk (Quotient.out p) = p :=
  Quotient.out_eq p

/-- The quotient constructor preserves bind with raw continuations. -/
@[simp] lemma bind_mk_mk (p : Raw α) (f : α → Raw β) :
    (mk p >>= fun a => mk (f a)) = mk (p >>= f) :=
  Quotient.sound (SameDist.bind_congr (.refl p) fun a => Quotient.exact (mk_out (mk (f a))))

private lemma out_bind_sameDist (ma : FinRatPMF α) (f : α → FinRatPMF β) :
    SameDist (Quotient.out (ma >>= f))
      (Raw.bind (Quotient.out ma) (fun a => Quotient.out (f a))) :=
  Quotient.exact ((Quotient.out_eq (ma >>= f)).trans (bind_eq_out ma f))

noncomputable instance : LawfulMonad FinRatPMF := LawfulMonad.mk'
  (id_map := fun x => by
    refine Quotient.inductionOn x fun p => ?_
    change (mk p >>= fun a => mk (pure a)) = mk p
    rw [bind_mk_mk, bind_pure])
  (pure_bind := fun x f => by
    change mk ((pure x : Raw _) >>= fun a => Quotient.out (f a)) = f x
    rw [pure_bind, mk_out])
  (bind_assoc := fun m f g => by
    refine Quotient.inductionOn m fun p => ?_
    change (mk p >>= f >>= g) = (mk p >>= fun a => f a >>= g)
    rw [bind_mk, bind_mk, bind_mk]
    apply Quotient.sound
    change SameDist
      ((p >>= fun a => Quotient.out (f a)) >>= fun b => Quotient.out (g b))
      (p >>= fun a => Quotient.out (f a >>= g))
    rw [bind_assoc]
    exact SameDist.bind_congr (.refl p) fun a => (out_bind_sameDist (f a) g).symm)
  (bind_pure_comp := fun _ _ => rfl)

instance instDecidableSameDist [DecidableEq α] (p q : Raw α) : Decidable (SameDist p q) := by
  let s := p.support ∪ q.support
  classical
  by_cases hs : ∀ x ∈ s, p.prob x = q.prob x
  · exact isTrue (by
      refine .of_prob_eq fun x => ?_
      by_cases hx : x ∈ s
      · exact hs x hx
      · rw [Finset.notMem_union] at hx
        rw [Raw.prob_eq_zero_of_not_mem_support p hx.1,
          Raw.prob_eq_zero_of_not_mem_support q hx.2])
  · exact isFalse fun hpq => hs fun x _ => hpq.prob_eq x

instance [DecidableEq α] : BEq (Raw α) where
  beq p q := decide (SameDist p q)

@[simp] lemma beq_iff_sameDist [DecidableEq α] (p q : Raw α) :
    (p == q) = true ↔ SameDist p q :=
  decide_eq_true_iff

end FinRatPMF
