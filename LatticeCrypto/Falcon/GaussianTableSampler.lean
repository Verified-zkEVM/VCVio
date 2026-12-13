/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/

module
public import LatticeCrypto.Falcon.Arithmetic
public import LatticeCrypto.DiscreteGaussian
public import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# A public sampler on `R_q × R_q` from a Gaussian table

`Falcon.gaussianTableSampler p` draws a pair `(s₁, s₂) ∈ R_q × R_q` from a table of weights. The
weight of a residue `r` mod `q` (`Falcon.gaussianTableWeight`) is `w(r) = ⌈2^128 · ρ_σ(z)⌉`, where
`ρ_σ(z) = exp(-z² / (2σ²))` is the Gaussian weight at `σ = p.sigma`, the signing standard
deviation, and `z` is the representative of `r` with `|z| ≤ (q - 1) / 2` (`ZMod.valMinAbs`). The
total weight is `W` (`Falcon.gaussianTableTotal`). The sampler draws an index vector uniformly
from `(Σ r, Fin (w r)) ^ (2 * p.n)` and keeps the residue of each index. Its law is exact
(`Falcon.evalDist_gaussianTableSampler_singleton`): a pair whose `2 * p.n` coefficients are the
`xᵢ` has mass `∏ᵢ w(xᵢ) / W ^ (2 * p.n)`, so the coefficients are independent and each takes the
residue `r` with probability `w(r) / W`. The weights are the Gaussian weights scaled by `2^128` and
rounded up; the probabilities `w(r) / W` approximate the discrete Gaussian `D_{ℤ,σ}` truncated to
`|z| ≤ (q - 1) / 2` (one integer per residue) and reduced mod `q`. The sampler uses neither key
nor the Falcon primitives.

It is the input distribution of the public ideal sampler of `LatticeCrypto.Falcon.Security`,
which conditions it on a target and the norm bound, as the preimage sampler of [GPV08]
(Section 5.3.2) conditions its input distribution `D_{ℤ^m,s}` on the syndrome (Lemma 5.2).
Rounding up keeps every weight at least `1`, so every point of `R_q × R_q` has mass at least
`(W ^ (2 * p.n))⁻¹` (`Falcon.inv_le_evalDist_gaussianTableSampler_singleton`); the conditioned
sampler is therefore defined at every target that has a short preimage.

Not proved here: how close the table is to `D_{ℤ,σ}` or to the Gaussian over `ℤ` reduced mod `q`.

## References

- [GPV08]: Gentry, Peikert, Vaikuntanathan. "How to Use a Short Basis: Trapdoors for Hard
  Lattices and New Cryptographic Constructions." Full version (2008) of the STOC 2008 paper
  "Trapdoors for Hard Lattices and New Cryptographic Constructions." Lemma 5.2 and
  Section 5.3.2.
-/

public section

open OracleComp MeasureTheory
open scoped ENNReal

namespace Falcon

variable (p : Params)

/-- The weight of the residue `r` mod `q` in the table: `⌈2^128 · ρ_σ(z)⌉`, where `σ = p.sigma`,
`z = r.valMinAbs` is the representative of `r` with `|z| ≤ (q - 1) / 2`, and
`ρ_σ(z) = exp(-z² / (2σ²))` is `LatticeCrypto.discreteGaussianWeight` centred at `0`. -/
@[expose] noncomputable def gaussianTableWeight (r : Coeff) : ℕ :=
  ⌈(2 : ℝ) ^ 128 * LatticeCrypto.discreteGaussianWeight p.sigma 0 r.valMinAbs⌉₊

/-- The total weight of the table, `∑ r, gaussianTableWeight p r`. -/
@[expose] noncomputable def gaussianTableTotal : ℕ :=
  ∑ r : Coeff, gaussianTableWeight p r

/-- Every residue has weight at least `1`. -/
theorem one_le_gaussianTableWeight (r : Coeff) : 1 ≤ gaussianTableWeight p r :=
  Nat.one_le_ceil_iff.2 (mul_pos (by positivity) (LatticeCrypto.discreteGaussianWeight_pos _ _ _))

/-- The indices of the table: a residue `r` together with one of its `gaussianTableWeight p r`
slots. -/
abbrev GaussianTableIndex := Σ r : Coeff, Fin (gaussianTableWeight p r)

instance : Nonempty (GaussianTableIndex p) :=
  ⟨⟨0, ⟨0, one_le_gaussianTableWeight p 0⟩⟩⟩

/-- One table index for each of the `2 * p.n` coefficients of a pair in `R_q × R_q`. -/
abbrev GaussianTableDraws := (Fin p.n → GaussianTableIndex p) × (Fin p.n → GaussianTableIndex p)

/-- The pair of polynomials whose coefficients are the residues of the indices. -/
@[expose] def gaussianTableDecode (d : GaussianTableDraws p) : Rq p.n × Rq p.n :=
  ((polyBackend p.n).equivPi.symm fun i => (d.1 i).1,
    (polyBackend p.n).equivPi.symm fun i => (d.2 i).1)

/-- **The public Gaussian-table sampler on `R_q × R_q`.** Draw one index of the table for each of
the `2 * p.n` coefficients, uniformly from `GaussianTableDraws p`, and return the polynomials of
their residues (`gaussianTableDecode`). The coefficients are independent, and each takes the
residue `r` with probability `gaussianTableWeight p r / gaussianTableTotal p`
(`evalDist_gaussianTableSampler_singleton`). The sampler takes no key. -/
@[expose] noncomputable def gaussianTableSampler : ProbComp (Rq p.n × Rq p.n) :=
  letI : SampleableType (GaussianTableDraws p) := SampleableType.ofFintype _
  gaussianTableDecode p <$> ($ᵗ (GaussianTableDraws p))

/-- **The law of the Gaussian-table sampler.** The pair `x = (s₁, s₂)` has mass
`∏ᵢ w(s₁ᵢ) · ∏ᵢ w(s₂ᵢ) / W ^ (2 * p.n)` under `gaussianTableSampler p`, where `w` is
`gaussianTableWeight p`, `W` is `gaussianTableTotal p`, and `s₁ᵢ`, `s₂ᵢ` are the coefficients of
`s₁`, `s₂`. -/
theorem evalDist_gaussianTableSampler_singleton [MeasurableSpace (Rq p.n × Rq p.n)]
    [MeasurableSingletonClass (Rq p.n × Rq p.n)] (x : Rq p.n × Rq p.n) :
    𝒟[gaussianTableSampler p] {x} =
      ((∏ i, gaussianTableWeight p ((polyBackend p.n).coeff x.1 i)) *
          ∏ i, gaussianTableWeight p ((polyBackend p.n).coeff x.2 i) : ℕ) /
        ((gaussianTableTotal p ^ (2 * p.n) : ℕ) : ℝ≥0∞) := by
  classical
  let : SampleableType (GaussianTableDraws p) := SampleableType.ofFintype _
  have hcard : Fintype.card (GaussianTableDraws p) = gaussianTableTotal p ^ (2 * p.n) := by
    simp only [GaussianTableDraws, GaussianTableIndex, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_sigma, Fintype.card_fin]
    rw [two_mul, pow_add]
    rfl
  have hfib (y : Fin p.n → Coeff) :
      Fintype.card {f : Fin p.n → GaussianTableIndex p // ∀ i, (f i).1 = y i} =
        ∏ i, gaussianTableWeight p (y i) := by
    rw [Fintype.card_congr (Equiv.subtypePiEquivPi.trans
      (Equiv.piCongrRight fun i => Equiv.sigmaSubtype (y i))), Fintype.card_pi]
    simp
  have hdec (d : GaussianTableDraws p) : gaussianTableDecode p d = x ↔
      (∀ i, (d.1 i).1 = (polyBackend p.n).coeff x.1 i) ∧
        ∀ i, (d.2 i).1 = (polyBackend p.n).coeff x.2 i := by
    simp only [gaussianTableDecode, Prod.ext_iff, Equiv.symm_apply_eq, funext_iff,
      LatticeCrypto.PolyBackend.equivPi_apply]
    exact Iff.rfl
  rw [← prEvent_eq_evalDist_singleton, gaussianTableSampler, prEvent_map,
    SampleableType.prEvent_uniformSample, hcard, ← Fintype.card_subtype,
    Fintype.card_congr ((Equiv.subtypeEquivRight hdec).trans (Equiv.subtypeProdEquivProd
      (p := fun f : Fin p.n → GaussianTableIndex p =>
        ∀ i, (f i).1 = (polyBackend p.n).coeff x.1 i)
      (q := fun f : Fin p.n → GaussianTableIndex p =>
        ∀ i, (f i).1 = (polyBackend p.n).coeff x.2 i))),
    Fintype.card_prod, hfib, hfib]
  rfl

/-- **Every point has positive mass.** Every pair in `R_q × R_q` has mass at least
`(gaussianTableTotal p ^ (2 * p.n))⁻¹` under `gaussianTableSampler p`, since every weight is at
least `1` (`evalDist_gaussianTableSampler_singleton`). -/
theorem inv_le_evalDist_gaussianTableSampler_singleton [MeasurableSpace (Rq p.n × Rq p.n)]
    [MeasurableSingletonClass (Rq p.n × Rq p.n)] (x : Rq p.n × Rq p.n) :
    ((gaussianTableTotal p ^ (2 * p.n) : ℕ) : ℝ≥0∞)⁻¹ ≤ 𝒟[gaussianTableSampler p] {x} := by
  rw [evalDist_gaussianTableSampler_singleton, div_eq_mul_inv]
  refine le_mul_of_one_le_left' ?_
  exact_mod_cast Nat.mul_pos (Finset.prod_pos fun i _ => one_le_gaussianTableWeight p _)
    (Finset.prod_pos fun i _ => one_le_gaussianTableWeight p _)

end Falcon
