/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: VCVio Contributors
-/

module

public import VCVio.Quantum.Oracle.Permutation.DuplexStateRestoration
public import VCVio.Quantum.Oracle.Permutation.RandomFunctionInTree

/-!
# The zero-rate / nonzero-rate split of a duplex over one random function (Model II)

This module formalizes the deterministic and counting parts of Theorem Q2-II (Lemma A, and the
counting that feeds Lemma D)
(§7.8 of Aria Naraghi's *Post-quantum soundness of leanVM*,
`https://github.com/aryaethn/leanvm-pq-soundness`, draft v0.10) for the
`DuplexGrindingProtocol` of `DuplexStateRestoration.lean` run over a random function
`f : S → S` (`qromSpec S S`).

Write `S ≃ Rate × Cap` for the splitting. The inputs `{s | (split s).1 = 0}` of zero rate are
exactly the calls that the squeeze links and the zero absorb blocks make. Holding `f` fixed on them
and compressing only the nonzero-rate half is the idea of §7.8.

* **Definitions.** `Quantum.capMap` (the capacity map `F` of `f` on zero-rate inputs),
  `Quantum.squeezeVec` (the squeeze vector from a capacity), `Quantum.inTree` (the depth-`L`
  in-tree of a capacity).
* **Lemma A (a group is a function of its start).** `Quantum.duplexChain_succ_eq_squeezeVec`,
  `Quantum.duplexChain_eq_chainVec` (with `Quantum.chainVec`, the vector `Φ_h` of §7.8),
  `Quantum.duplexChainInputs_tail_zeroRate`, `Quantum.capacity_duplexChain_succ`,
  `Quantum.DuplexGrindingProtocol.startInput_rate_ne_zero`.
* **Lemma B (in-trees)**: `Quantum.inTree_tail_target`, in `RandomFunctionInTree.lean`, with the
  counting bound `Quantum.card_orbitMeets_le` and `Quantum.card_badOutputs_le` here.
* **Lemma D (the database partition)**: in `DuplexSplitDatabase.lean` (Claims 1 and 2, counting
  for Claim 3) and `DuplexSplitFlip.lean` (the prefix-level step and the flip statement).

## References

* Aria Naraghi, *Post-quantum soundness of leanVM*, draft v0.10, §7.8
  (`https://github.com/aryaethn/leanvm-pq-soundness`).
* Chiesa, Di, Hu, and Zheng, ePrint 2025/2166, §6 (state restoration) and Corollary 5.8.
-/

public section

open scoped ENNReal

namespace Quantum

/-! ## The capacity map and the squeeze vector -/

section CapMap

variable {S Rate Cap : Type} [Zero Rate]

/-- The zero-rate inputs of `split`: the calls that squeeze links and zero absorb blocks make. -/
@[expose]
def zeroRate (split : S ≃ Rate × Cap) : Set S :=
  {s | (split s).1 = 0}

/-- The capacity map of `f` on zero-rate inputs: `c ↦ cap (f (0, c))`. In §7.8 this is the random
function `F(c) := cap (h (0, c))`. -/
@[expose]
def capMap (split : S ≃ Rate × Cap) (f : S → S) (c : Cap) : Cap :=
  (split (f (split.symm (0, c)))).2

/-- The capacity map of `π` is that of `f` when they agree on zero-rate inputs. -/
theorem capMap_congr (split : S ≃ Rate × Cap) {π f : S → S}
    (hπ : ∀ x ∈ zeroRate split, π x = f x) : capMap split π = capMap split f := by
  funext c
  simp [capMap, hπ _ (show split.symm (0, c) ∈ zeroRate split by simp [zeroRate])]

/-- The squeeze vector from capacity `c`: the `n` outputs of `f` at `(0, c)`, `(0, F c)`, …,
`(0, F^{n-1} c)`, with `F = capMap split f`. -/
@[expose]
def squeezeVec (split : S ≃ Rate × Cap) (f : S → S) (c : Cap) (n : ℕ) : Fin n → Rate × Cap :=
  fun j ↦ split (f (split.symm (0, (capMap split f)^[j] c)))

/-- The depth-`L` in-tree of capacity `c`: the capacities that reach `c` within `L` applications of
`capMap split f`. -/
@[expose]
noncomputable def inTree [Fintype Cap] (split : S ≃ Rate × Cap) (f : S → S) (L : ℕ) (c : Cap) :
    Finset Cap :=
  inTreeOf (capMap split f) L c

theorem squeezeVec_zero (split : S ≃ Rate × Cap) (f : S → S) (c : Cap) :
    squeezeVec split f c 0 = Fin.elim0 :=
  Subsingleton.elim _ _

theorem squeezeVec_succ (split : S ≃ Rate × Cap) (f : S → S) (c : Cap) (n : ℕ) :
    squeezeVec split f c (n + 1) =
      Fin.cons (split (f (split.symm (0, c)))) (squeezeVec split f (capMap split f c) n) := by
  funext j
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · simp [squeezeVec]
  · simp [squeezeVec, Function.iterate_succ_apply]

theorem mem_inTree_iff [Fintype Cap] (split : S ≃ Rate × Cap) (f : S → S) (L : ℕ)
    (c c' : Cap) : c' ∈ inTree split f L c ↔ ∃ a ≤ L, (capMap split f)^[a] c' = c :=
  mem_inTreeOf_iff _ _ _ _

theorem mem_inTree_self [Fintype Cap] (split : S ≃ Rate × Cap) (f : S → S) (L : ℕ) (c : Cap) :
    c ∈ inTree split f L c :=
  (mem_inTree_iff split f L c c).mpr ⟨0, Nat.zero_le _, rfl⟩

end CapMap

/-! ## Lemma A: a group is a function of its start -/

section LemmaA

variable {S Rate Cap : Type} [Zero Rate]

/-- **Lemma A, part 1** (draft §7.8, Lemma A). A chain of `m + 1` links from `x` is the first
output `split (f x)` followed by the squeeze vector from its capacity. -/
theorem duplexChain_succ_eq_squeezeVec (split : S ≃ Rate × Cap) (f : S → S) (m : ℕ) (x : S) :
    duplexChain split f (m + 1) x =
      split (f x) :: List.ofFn (squeezeVec split f (split (f x)).2 m) := by
  induction m generalizing x with
  | zero => simp [duplexChain_one, squeezeVec_zero]
  | succ m ih =>
    rw [duplexChain_succ, ih, squeezeVec_succ, List.ofFn_succ]
    simp [capMap]

/-- The inputs of the `m` links of a duplex chain from `x` along `π`. -/
@[expose]
def duplexChainInputs (split : S ≃ Rate × Cap) (π : S → S) : ℕ → S → List S
  | 0, _ => []
  | m + 1, x => x :: duplexChainInputs split π m (split.symm (0, (split (π x)).2))

@[simp]
theorem duplexChainInputs_length (split : S ≃ Rate × Cap) (π : S → S) (m : ℕ) (x : S) :
    (duplexChainInputs split π m x).length = m := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => simp [duplexChainInputs, ih]

/-- **Lemma A, part 2**: every link after the first has a zero-rate input. -/
theorem duplexChainInputs_tail_zeroRate (split : S ≃ Rate × Cap) (π : S → S) (m : ℕ) (x : S) :
    ∀ z ∈ (duplexChainInputs split π m x).tail, z ∈ zeroRate split := by
  induction m generalizing x with
  | zero => simp [duplexChainInputs]
  | succ m ih =>
    intro z hz
    cases m with
    | zero => simp [duplexChainInputs] at hz
    | succ m =>
      simp only [duplexChainInputs, List.tail_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · simp [zeroRate]
      · exact ih _ z (by simpa [duplexChainInputs] using hz)

/-- **Lemma A, part 2'**: the `j`-th link input after the first is `(0, F^{j-1}(cap y₁))`, where
`y₁ = split (f x)` is the first output. -/
theorem duplexChainInputs_succ_eq (split : S ≃ Rate × Cap) (f : S → S) (m : ℕ) (x : S) :
    duplexChainInputs split f (m + 1) x =
      x :: List.ofFn (fun j : Fin m ↦
        split.symm (0, (capMap split f)^[j] (split (f x)).2)) := by
  induction m generalizing x with
  | zero => simp [duplexChainInputs]
  | succ m ih =>
    rw [duplexChainInputs, ih, List.ofFn_succ]
    simp [capMap, Function.iterate_succ_apply]

/-- **Lemma A, part 3**: for `m ≥ 1` the capacity after a chain of `m` links from `x` is
`F^{m-1}` applied to the capacity of the first output. -/
theorem getLast?_duplexChain_succ (split : S ≃ Rate × Cap) (f : S → S) (m : ℕ) (x : S) :
    ((duplexChain split f (m + 1) x).getLast?).map Prod.snd =
      some ((capMap split f)^[m] (split (f x)).2) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    have h := ih (split.symm (0, (split (f x)).2))
    rw [duplexChain_succ split f (m + 1) x, List.getLast?_cons]
    cases hc : (duplexChain split f (m + 1) (split.symm (0, (split (f x)).2))).getLast? with
    | none => simp [hc] at h
    | some y =>
      simp only [hc, Option.map_some, Option.some.injEq] at h
      simp only [Option.getD_some, Option.map_some, h, Function.iterate_succ_apply]
      rfl

/-- The capacity after a chain of `m + 1` links: `getLast` form of
`getLast?_duplexChain_succ`. -/
theorem capacity_duplexChain_succ (split : S ≃ Rate × Cap) (f : S → S) (m : ℕ) (x : S) :
    ((duplexChain split f (m + 1) x).getLast
        (by simp [← List.length_pos_iff, duplexChain_length])).2 =
      (capMap split f)^[m] (split (f x)).2 := by
  have h := getLast?_duplexChain_succ split f m x
  rw [List.getLast?_eq_getLast_of_ne_nil (by simp [← List.length_pos_iff, duplexChain_length])]
    at h
  simpa using h

/-- The last output of a chain of `m ≥ 1` links, in the form `replayRounds` reads it. -/
theorem capacity_duplexChain_getElem (split : S ≃ Rate × Cap) (f : S → S) {m : ℕ} (hm : 1 ≤ m)
    (x : S) (h : (duplexChain split f m x).length - 1 < (duplexChain split f m x).length) :
    ((duplexChain split f m x)[(duplexChain split f m x).length - 1]'h).2 =
      (capMap split f)^[m - 1] (split (f x)).2 := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [← List.getLast_eq_getElem (l := duplexChain split f (m + 1) x)
    (by simp [← List.length_pos_iff, duplexChain_length]), capacity_duplexChain_succ]
  rfl

/-- The output vector of a group of `n` links whose first output is `split u`:
`Φ(u) = (split u, h (0, c), h (0, F c), …)` with `c = cap (split u)` (§7.8, Lemma A). It is a
function of `u` and of `f` on zero-rate inputs only. -/
@[expose]
def chainVec (split : S ≃ Rate × Cap) (f : S → S) (u : S) (n : ℕ) : Fin n → Rate × Cap :=
  fun j ↦ if h : j.val = 0 then split u else
    squeezeVec split f (split u).2 (n - 1) ⟨j.val - 1, by have := j.isLt; omega⟩

theorem chainVec_zero (split : S ≃ Rate × Cap) (f : S → S) (u : S) {n : ℕ} (hn : 0 < n) :
    chainVec split f u n ⟨0, hn⟩ = split u := by
  simp [chainVec]

/-- `squeezeVec` reads `f` on zero-rate inputs only. -/
theorem squeezeVec_congr (split : S ≃ Rate × Cap) {π f : S → S}
    (hπ : ∀ x ∈ zeroRate split, π x = f x) (c : Cap) (n : ℕ) :
    squeezeVec split π c n = squeezeVec split f c n := by
  funext j
  simp [squeezeVec, capMap_congr split hπ,
    hπ _ (show split.symm (0, (capMap split f)^[j] c) ∈ zeroRate split by simp [zeroRate])]

/-- **Lemma A, part 5.** The chain of `n ≥ 1` links from `x` along `π` is `chainVec` of the first
output `π x`, when `π` is `f` on zero-rate inputs. -/
theorem duplexChain_eq_chainVec (split : S ≃ Rate × Cap) {π f : S → S}
    (hπ : ∀ x ∈ zeroRate split, π x = f x) {n : ℕ} (hn : 1 ≤ n) (x : S) :
    duplexChain split π n x = List.ofFn (chainVec split f (π x) n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [duplexChain_succ_eq_squeezeVec, squeezeVec_congr split hπ, List.ofFn_succ]
  congr 1

end LemmaA

/-! ## Lemma B (in-trees) and counting -/

section Counting

variable {S Rate Cap : Type} [Zero Rate] [Fintype Cap] [DecidableEq Cap]

open Classical in
/-- The capacities whose orbit meets `A` within `L` steps of `capMap split f`. -/
@[expose]
noncomputable def orbitMeets (split : S ≃ Rate × Cap) (f : S → S) (L : ℕ) (A : Finset Cap) :
    Finset Cap :=
  Finset.univ.filter fun c ↦ ∃ a ≤ L, (capMap split f)^[a] c ∈ A

theorem mem_orbitMeets (split : S ≃ Rate × Cap) (f : S → S) (L : ℕ) (A : Finset Cap) (c : Cap) :
    c ∈ orbitMeets split f L A ↔ ∃ a ≤ L, (capMap split f)^[a] c ∈ A := by
  simp [orbitMeets]

theorem orbitMeets_eq_biUnion (split : S ≃ Rate × Cap) (f : S → S) (L : ℕ) (A : Finset Cap) :
    orbitMeets split f L A = A.biUnion (inTree split f L) := by
  ext c
  simp only [mem_orbitMeets, Finset.mem_biUnion, mem_inTree_iff]
  constructor
  · rintro ⟨a, ha, hc⟩; exact ⟨_, hc, a, ha, rfl⟩
  · rintro ⟨c₀, hc₀, a, ha, rfl⟩; exact ⟨a, ha, hc₀⟩

theorem orbitMeets_mono (split : S ≃ Rate × Cap) (f : S → S) (L : ℕ) {A A' : Finset Cap}
    (h : A ⊆ A') : orbitMeets split f L A ⊆ orbitMeets split f L A' := by
  intro c hc
  rw [mem_orbitMeets] at hc ⊢
  obtain ⟨a, ha, hc⟩ := hc
  exact ⟨a, ha, h hc⟩

/-- **Lemma D, Claim 3 (counting part).** If every depth-`L` in-tree has at most `M` elements, the
capacities whose orbit meets a set `A` within `L` steps number at most `|A| M`. -/
theorem card_orbitMeets_le (split : S ≃ Rate × Cap) (f : S → S) (L : ℕ) (A : Finset Cap) (M : ℕ)
    (hM : ∀ c, (inTree split f L c).card ≤ M) :
    (orbitMeets split f L A).card ≤ A.card * M := by
  rw [orbitMeets_eq_biUnion]
  calc (A.biUnion (inTree split f L)).card
      ≤ ∑ c ∈ A, (inTree split f L c).card := Finset.card_biUnion_le
    _ ≤ A.card • M := Finset.sum_le_card_nsmul _ _ _ fun c _ ↦ hM c
    _ = A.card * M := smul_eq_mul _ _

variable [Fintype S] [Fintype Rate]

open Classical in
/-- The outputs `u` whose capacity has an orbit that meets `A` within `L` steps. -/
@[expose]
noncomputable def badOutputs (split : S ≃ Rate × Cap) (f : S → S) (L : ℕ) (A : Finset Cap) :
    Finset S :=
  Finset.univ.filter fun u ↦ (split u).2 ∈ orbitMeets split f L A

omit [Fintype Rate] in
theorem mem_badOutputs (split : S ≃ Rate × Cap) (f : S → S) (L : ℕ) (A : Finset Cap) (u : S) :
    u ∈ badOutputs split f L A ↔ ∃ a ≤ L, (capMap split f)^[a] (split u).2 ∈ A := by
  simp [badOutputs, mem_orbitMeets]

omit [Fintype Rate] in
theorem badOutputs_mono (split : S ≃ Rate × Cap) (f : S → S) (L : ℕ) {A A' : Finset Cap}
    (h : A ⊆ A') : badOutputs split f L A ⊆ badOutputs split f L A' := by
  intro u hu
  rw [mem_badOutputs] at hu ⊢
  obtain ⟨a, ha, hu⟩ := hu
  exact ⟨a, ha, h hu⟩

theorem card_badOutputs_le (split : S ≃ Rate × Cap) (f : S → S) (L : ℕ) (A : Finset Cap) (M : ℕ)
    (hM : ∀ c, (inTree split f L c).card ≤ M) :
    (badOutputs split f L A).card ≤ A.card * M * Fintype.card Rate := by
  have h1 : (badOutputs split f L A).card =
      ((Finset.univ : Finset Rate) ×ˢ orbitMeets split f L A).card := by
    refine Finset.card_equiv split ?_
    intro u
    simp [badOutputs]
  rw [h1, Finset.card_product, Finset.card_univ, mul_comm]
  exact Nat.mul_le_mul_right _ (card_orbitMeets_le split f L A M hM)

end Counting

/-! ## Absorbing blocks -/

section Absorb

variable {S Rate Cap : Type}

/-- The inputs of the permutation calls that absorb `blocks` through `π`, starting from capacity
`cap`: the call that absorbs `r` with capacity `c` has input `split.symm (r, c)`. -/
@[expose]
def absorbInputs (split : S ≃ Rate × Cap) (π : S → S) : List Rate → Cap → List S
  | [], _ => []
  | r :: rs, c =>
    split.symm (r, c) :: absorbInputs split π rs (split (π (split.symm (r, c)))).2

@[simp]
theorem absorbInputs_nil (split : S ≃ Rate × Cap) (π : S → S) (c : Cap) :
    absorbInputs split π [] c = [] :=
  rfl

theorem duplexAbsorbBlocks_append (split : S ≃ Rate × Cap) (π : S → S) (l₁ l₂ : List Rate)
    (c : Cap) :
    duplexAbsorbBlocks split π (l₁ ++ l₂) c =
      duplexAbsorbBlocks split π l₂ (duplexAbsorbBlocks split π l₁ c) := by
  simp [duplexAbsorbBlocks, List.foldl_append]

theorem duplexAbsorbBlocks_concat (split : S ≃ Rate × Cap) (π : S → S) (l : List Rate) (r : Rate)
    (c : Cap) :
    duplexAbsorbBlocks split π (l ++ [r]) c =
      (split (π (split.symm (r, duplexAbsorbBlocks split π l c)))).2 := by
  rw [duplexAbsorbBlocks_append]
  rfl

theorem absorbInputs_append (split : S ≃ Rate × Cap) (π : S → S) (l₁ l₂ : List Rate) (c : Cap) :
    absorbInputs split π (l₁ ++ l₂) c =
      absorbInputs split π l₁ c ++ absorbInputs split π l₂ (duplexAbsorbBlocks split π l₁ c) := by
  induction l₁ generalizing c with
  | nil => simp
  | cons r rs ih => simp [absorbInputs, ih]

theorem absorbInputs_concat (split : S ≃ Rate × Cap) (π : S → S) (l : List Rate) (r : Rate)
    (c : Cap) :
    absorbInputs split π (l ++ [r]) c =
      absorbInputs split π l c ++ [split.symm (r, duplexAbsorbBlocks split π l c)] := by
  rw [absorbInputs_append]
  rfl

/-- If `π` and `π'` agree on every input of the absorbing calls, they absorb the same capacity. -/
theorem duplexAbsorbBlocks_congr (split : S ≃ Rate × Cap) {π π' : S → S} (l : List Rate)
    (c : Cap) (h : ∀ x ∈ absorbInputs split π l c, π x = π' x) :
    duplexAbsorbBlocks split π l c = duplexAbsorbBlocks split π' l c := by
  induction l generalizing c with
  | nil => rfl
  | cons r rs ih =>
    have hx : π (split.symm (r, c)) = π' (split.symm (r, c)) :=
      h _ (by simp [absorbInputs])
    simp only [duplexAbsorbBlocks_cons, ← hx]
    exact ih _ fun y hy ↦ h y (by simp [absorbInputs, hy])

theorem absorbInputs_congr (split : S ≃ Rate × Cap) {π π' : S → S} (l : List Rate)
    (c : Cap) (h : ∀ x ∈ absorbInputs split π l c, π x = π' x) :
    absorbInputs split π l c = absorbInputs split π' l c := by
  induction l generalizing c with
  | nil => rfl
  | cons r rs ih =>
    have hx : π (split.symm (r, c)) = π' (split.symm (r, c)) :=
      h _ (by simp [absorbInputs])
    simp only [absorbInputs, ← hx]
    rw [ih _ fun y hy ↦ h y (by simp [absorbInputs, hy])]

/-- Zero blocks are zero-rate calls: absorbing `z` of them from capacity `c` applies `F = capMap`
`z` times, when `π` is `f` on zero-rate inputs. -/
theorem duplexAbsorbBlocks_replicate_zero [Zero Rate] (split : S ≃ Rate × Cap) {π f : S → S}
    (hπ : ∀ x ∈ zeroRate split, π x = f x) (z : ℕ) (c : Cap) :
    duplexAbsorbBlocks split π (List.replicate z 0) c = (capMap split f)^[z] c := by
  induction z generalizing c with
  | zero => rfl
  | succ z ih =>
    have hx : π (split.symm (0, c)) = f (split.symm (0, c)) := hπ _ (by simp [zeroRate])
    rw [List.replicate_succ, duplexAbsorbBlocks_cons, hx, ih, Function.iterate_succ_apply]
    rfl

/-- Absorbing `z` zero blocks gives zero-rate inputs. -/
theorem absorbInputs_replicate_zero [Zero Rate] (split : S ≃ Rate × Cap) (π : S → S) (z : ℕ)
    (c : Cap) :
    ∀ x ∈ absorbInputs split π (List.replicate z 0) c, x ∈ zeroRate split := by
  induction z generalizing c with
  | zero => simp
  | succ z ih =>
    intro x hx
    rw [List.replicate_succ, absorbInputs, List.mem_cons] at hx
    rcases hx with rfl | hx
    · simp [zeroRate]
    · exact ih _ x hx

/-- If `π` and `π'` agree on every input of a duplex chain, they give the same chain. -/
theorem duplexChain_congr [Zero Rate] (split : S ≃ Rate × Cap) {π π' : S → S} (m : ℕ) (x : S)
    (h : ∀ y ∈ duplexChainInputs split π m x, π y = π' y) :
    duplexChain split π m x = duplexChain split π' m x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    have hx : π x = π' x := h x (by simp [duplexChainInputs])
    rw [duplexChain_succ, duplexChain_succ, ← hx]
    congr 1
    exact ih _ fun y hy ↦ h y (by simp [duplexChainInputs, hy])

end Absorb

namespace DuplexGrindingProtocol

variable {S Rate Cap Stmt : Type} {k absorbMax : ℕ}
  [Fintype S] [DecidableEq S] [AddCommGroup S]
  [Fintype Rate] [DecidableEq Rate] [AddCommGroup Rate]
  [Fintype Cap] [DecidableEq Cap] [AddCommGroup Cap]
  (P : DuplexGrindingProtocol S Rate Cap Stmt k absorbMax)

/-- **Lemma A, part 4**: with `startRate_ne_zero`, the input of a group's first link has nonzero
rate. -/
theorem startInput_rate_ne_zero (i : Fin k) (ctx : P.Context i.castSucc) (m : P.Msg i)
    (n : P.Nonce i) (cap : Cap) :
    (P.split (P.split.symm ((P.absorbGroup i ctx m n).2, cap))).1 ≠ 0 := by
  simpa using P.startRate_ne_zero i ctx m n

/-- The seed input has nonzero rate. -/
theorem seedInput_rate_ne_zero (stmt : Stmt) :
    (P.split (P.split.symm (P.seedBlock stmt))).1 ≠ 0 := by
  simpa using P.seedRate_ne_zero stmt

end DuplexGrindingProtocol

end Quantum
