/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: VCVio Contributors
-/

module

public import VCVio.Quantum.Oracle.Permutation.DuplexSplit
public import VCVio.Quantum.Oracle.Permutation.RandomFunctionOrbit

/-!
# Lemma C, mean: the induced escape probability of a group, on average over `h`

The zero-rate half `h` of a function `f : S → S` on a duplex state `S ≃ Rate × Cap` is the map
`c ↦ f (0, c)` (`zeroHalf`). Under it, a group's output vector `chainVec split f u (n + 1)`
(Lemma A) is the orbit vector of `h` from `cap (split u)`, preceded by `split u`
(`chainVec_succ_eq_cons`), which is the object counted in `RandomFunctionOrbit.lean`.

* `Quantum.zeroHalf`: the half `h`, as a function `Cap → Rate × Cap`. `capMap` is its capacity
  part (`capMap_eq_snd_comp`).
* `Quantum.chainVec_succ_eq_cons`: `chainVec split f (split.symm y) (n + 1)` is
  `(y, orbit vector of h from cap y)`.
* `Quantum.lemmaC_mean` (**Lemma C, mean**, §7.8 of Aria Naraghi's *Post-quantum soundness of
  leanVM*, `https://github.com/aryaethn/leanvm-pq-soundness`, draft v0.10): for
  `B ⊆ (Rate × Cap)^m` with `m = n + 1`, the average over all `h : Cap → Rate × Cap` of the
  fraction of `y ∈ Rate × Cap` with `(y, orbit vector of h from cap y) ∈ B` is at most
  `|B| / |S|^m + (m - 1)(m - 2) / (2 |Cap|)`.

The concentration half of Lemma C (every `B` at once) is not formalized.

## References

* Aria Naraghi, *Post-quantum soundness of leanVM*, draft v0.10, §7.8, Lemma C.
-/

public section

namespace Quantum

variable {S Rate Cap : Type} [Zero Rate]

/-- The zero-rate half `h` of `f`: the output of `f` at the zero-rate input `(0, c)`. -/
@[expose]
def zeroHalf (split : S ≃ Rate × Cap) (f : S → S) (c : Cap) : Rate × Cap :=
  split (f (split.symm (0, c)))

theorem capMap_eq_snd_comp (split : S ≃ Rate × Cap) (f : S → S) :
    capMap split f = Prod.snd ∘ zeroHalf split f :=
  rfl

theorem squeezeVec_eq_orbVec (split : S ≃ Rate × Cap) (f : S → S) (c : Cap) (n : ℕ) :
    squeezeVec split f c n = OrbitMean.orbVec Prod.snd (zeroHalf split f) c n := by
  funext j
  simp only [squeezeVec, OrbitMean.orbVec, capMap_eq_snd_comp]
  rfl

/-- **The vector of a group, as an orbit vector.** The outputs of a group of `n + 1` links whose
first output is `y` are `y`, then the orbit vector of `h` from `cap y`. -/
theorem chainVec_succ_eq_cons (split : S ≃ Rate × Cap) (f : S → S) (y : Rate × Cap) (n : ℕ) :
    chainVec split f (split.symm y) (n + 1) =
      Fin.cons y (OrbitMean.orbVec Prod.snd (zeroHalf split f) y.2 n) := by
  funext j
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · simp [chainVec]
  · simp [chainVec, squeezeVec_eq_orbVec]

/-- **Lemma C, mean.** Let `B ⊆ (Rate × Cap)^{n+1}`, and `ρ = |Cap|`, `|S| = |Rate × Cap|`. Average
over all functions `h : Cap → Rate × Cap` (the zero-rate half of a uniform `f`, `zeroHalf`) the
fraction of `y ∈ Rate × Cap` whose group vector `(y, orbit vector of h from cap y)` lies in `B`.
It is at most `|B| / |S|^{n+1} + n (n - 1) / (2 ρ)`: with `m = n + 1`, the bound
`β_B + (m-1)(m-2)/(2ρ)` of §7.8. -/
theorem lemmaC_mean [Fintype Rate] [DecidableEq Rate] [Fintype Cap] [DecidableEq Cap]
    [Nonempty Cap] (n : ℕ)
    (B : Finset (Fin (n + 1) → Rate × Cap)) :
    ((∑ h : Cap → Rate × Cap, (Finset.univ.filter fun y : Rate × Cap ↦
        (Fin.cons y (OrbitMean.orbVec Prod.snd h y.2 n) : Fin (n + 1) → Rate × Cap) ∈ B).card :
          ℕ) : ℝ) /
        ((Fintype.card (Rate × Cap) : ℝ) ^ Fintype.card Cap * Fintype.card (Rate × Cap)) ≤
      (B.card : ℝ) / (Fintype.card (Rate × Cap) : ℝ) ^ (n + 1) +
        (n : ℝ) * (n - 1) / (2 * Fintype.card Cap) := by
  have : Nonempty (Rate × Cap) := ⟨(0, Classical.arbitrary Cap)⟩
  have hcap : ∀ a : Cap, (Finset.univ.filter fun v : Rate × Cap ↦ v.2 = a).card *
      Fintype.card Cap = Fintype.card (Rate × Cap) := by
    intro a
    have : (Finset.univ.filter fun v : Rate × Cap ↦ v.2 = a) =
        (Finset.univ : Finset Rate) ×ˢ ({a} : Finset Cap) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
        Finset.mem_singleton]
    rw [this, Finset.card_product, Finset.card_singleton, Fintype.card_prod]
    simp
  have h := OrbitMean.sum_card_le Prod.snd hcap n B
  have hN : (0 : ℝ) < Fintype.card (Rate × Cap) := by exact_mod_cast Fintype.card_pos
  have ha : (0 : ℝ) < Fintype.card Cap := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ (by positivity)]
  refine h.trans (le_of_eq ?_)
  field_simp
  ring

end Quantum
