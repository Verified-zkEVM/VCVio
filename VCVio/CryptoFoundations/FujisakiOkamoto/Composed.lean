/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import VCVio.CryptoFoundations.FujisakiOkamoto.UTransform
public import VCVio.CryptoFoundations.FujisakiOkamoto.UTransform.Security
public import VCVio.CryptoFoundations.FujisakiOkamoto.TTransformBound

/-!
# Composed Fujisaki-Okamoto Transform

This file exposes the composed two-RO Fujisaki-Okamoto transform together with a single-RO
specialization for the `H(m)` branch. `FujisakiOkamoto.IND_CCA_Advantage_le` is the composed
IND-CCA bound of the implicit-rejection transform. It is the bound of the U transform, with its
OW-PCVA term replaced through the T transform by the OW-CPA advantage of
`FujisakiOkamoto.indCcaOwCpaReduction`.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

variable {M PK SK R C KD K KPRF : Type}

/-- The canonical two-RO Fujisaki-Okamoto family is the U-transform instantiated with a
variant-specific key-derivation input and rejection policy. -/
def FujisakiOkamoto
    (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C)
    (kdInput : M → C → KD)
    (policy : FujisakiOkamoto.RejectionPolicy K C)
    [DecidableEq M] [DecidableEq C] [DecidableEq KD]
    [SampleableType M] [SampleableType R] [SampleableType K] :
    KEMScheme (OracleComp (UTransform.oracleSpec M R KD K))
      K PK ((PK × SK) × policy.FallbackState) C :=
  UTransform (m := OracleComp (UTransform.oracleSpec M R KD K)) pke kdInput policy

namespace FujisakiOkamoto

/-- The hash-oracle interface for the single-RO FO variant: one public oracle maps `(pkh pk, m)`
to both encryption coins and the shared key. -/
abbrev singleROHashOracleSpec (PKHash M R K : Type) :=
  (PKHash × M) →ₒ (R × K)

/-- The full oracle world for the single-RO FO variant, consisting of unrestricted public
randomness plus the combined `(pkh pk, m) ↦ (r, k)` random oracle. -/
abbrev singleROOracleSpec (PKHash M R K : Type) :=
  unifSpec + singleROHashOracleSpec PKHash M R K

/-- Cache state for the single lazy random oracle used by the single-RO FO variant. -/
abbrev SingleROQueryCache (PKHash M R K : Type) :=
  (singleROHashOracleSpec PKHash M R K).QueryCache

/-- Lazy single random oracle returning both coins and the derived key. -/
@[simps]
def singleROOracleImpl {PKHash M R K : Type}
    [DecidableEq PKHash] [DecidableEq M] [SampleableType R] [SampleableType K] :
    QueryImpl (singleROHashOracleSpec PKHash M R K)
      (StateT (SingleROQueryCache PKHash M R K) ProbComp) where
  toFun inp := do
    let cache ← get
    match cache inp with
    | some out => return out
    | none =>
        let r ← ($ᵗ R : ProbComp R)
        let k ← ($ᵗ K : ProbComp K)
        let out : R × K := (r, k)
        set (cache.cacheQuery inp out)
        return out

/-- Single-RO FO hash world: both the encryption coins and the shared key are derived from the
same public random-oracle query on `(pkh pk, msg)`. -/
def singleROVariant
    {PKHash : Type}
    (pkh : PK → PKHash)
    [DecidableEq PKHash] [DecidableEq M] [SampleableType R] [SampleableType K] :
    Variant (singleROHashOracleSpec PKHash M R K) M PK C R K where
  QueryCache := SingleROQueryCache PKHash M R K
  initCache := ∅
  queryImpl := singleROOracleImpl (PKHash := PKHash) (M := M) (R := R) (K := K)
  deriveCoins := fun {m} [Monad m] [MonadLiftT ProbComp m]
      [HasQuery (singleROHashOracleSpec PKHash M R K) m] pk msg => do
    let out ← HasQuery.query (spec := singleROHashOracleSpec PKHash M R K) (m := m) (pkh pk, msg)
    return out.1
  deriveKey := fun {m} [Monad m] [MonadLiftT ProbComp m]
      [HasQuery (singleROHashOracleSpec PKHash M R K) m] pk msg _c => do
    let out ← HasQuery.query (spec := singleROHashOracleSpec PKHash M R K) (m := m) (pkh pk, msg)
    return out.2

/-- Single-RO specialization for the `H(m)` branch. The oracle input is `(pkh pk, m)` and the
oracle output supplies both the encryption coins and the shared key. -/
def singleRO
    {PKHash : Type}
    (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C)
    (pkh : PK → PKHash)
    (policy : RejectionPolicy K C)
    [DecidableEq PKHash] [DecidableEq M] [DecidableEq C]
    [SampleableType M] [SampleableType R] [SampleableType K] :
    KEMScheme (OracleComp (singleROOracleSpec PKHash M R K))
      K PK ((PK × SK) × policy.FallbackState) C :=
  scheme (m := OracleComp (singleROOracleSpec PKHash M R K))
    pke (singleROVariant (PK := PK) (C := C) (R := R) (K := K) pkh) policy

/-- Runtime bundle for the canonical two-RO Fujisaki-Okamoto oracle world. -/
noncomputable def twoRORuntime
    [DecidableEq M] [DecidableEq KD]
    [SampleableType R] [SampleableType K] :
    ProbCompRuntime (OracleComp (UTransform.oracleSpec M R KD K)) :=
  UTransform.runtime (R := R) (KD := KD) (K := K)

/-- Runtime bundle for the single-RO Fujisaki-Okamoto oracle world. -/
noncomputable def singleRORuntime
    {PKHash : Type}
    [DecidableEq PKHash] [DecidableEq M] [SampleableType R] [SampleableType K] :
    ProbCompRuntime (OracleComp (singleROOracleSpec PKHash M R K)) :=
  ProbCompRuntime.withStateOracle
    (singleROOracleImpl (PKHash := PKHash) (M := M) (R := R) (K := K))
    (∅ : SingleROQueryCache PKHash M R K)

end FujisakiOkamoto

/-! ## Composed IND-CCA bound for the implicit-rejection FO transform

The U-transform bound `UTransformSecurity.IND_CCA_Advantage_le` leaves an OW-PCVA term for
`UTransformSecurity.owPcaReduction`. The T-transform bound `TTransform.OW_PCVA_Advantage_le`, at
`qV = 0`, turns it into an OW-CPA term for `TTransform.owCpaReduction`. Its `γ` term vanishes
because no validity queries are made, so `γ` is instantiated with `1`, which every scheme
satisfies. -/

namespace FujisakiOkamoto

open KEMScheme PRFScheme

section composed

variable [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K]
  [Fintype M]

/-- The OW-CPA reduction behind the composed IND-CCA bound. It is `TTransform.owCpaReduction`
with hash and plaintext-checking budget `qH₁ + qH₂`, applied to the OW-PCVA reduction
`UTransformSecurity.owPcaReduction adv`. -/
noncomputable def indCcaOwCpaReduction (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C)
    {prf : PRFScheme KPRF C K} (qH₁ qH₂ : ℕ)
    (adv : IND_CCA_Adversary (UTransformSecurity.uKEM pke prf)) : pke.OW_CPA_Adversary :=
  TTransform.owCpaReduction pke (qH₁ + qH₂) (qH₁ + qH₂)
    (UTransformSecurity.owPcaReduction adv)

/-- **Composed IND-CCA bound for the implicit-rejection FO transform in the random oracle
model.** The bound is `UTransformSecurity.IND_CCA_Advantage_le` with its OW-PCVA term
`OW_PCVA_Advantage TTransform.runtime (owPcaReduction adv)` replaced, through
`TTransform.OW_PCVA_Advantage_le` at `qV = 0`, by `2 * (qH₁ + qH₂) * δ` plus
`(2 * (qH₁ + qH₂) + 1)` times the OW-CPA advantage of `indCcaOwCpaReduction`. The `δ`-correctness
hypothesis `hδ` is the only correctness assumption; no `γ` term appears. -/
theorem IND_CCA_Advantage_le {δ : ℝ≥0∞} (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C)
    (hδ : pke.deltaCorrect δ) {prf : PRFScheme KPRF C K}
    (adv : IND_CCA_Adversary (UTransformSecurity.uKEM pke prf)) {qH₁ qD₁ qH₂ qD₂ : ℕ}
    (hq : UTransformSecurity.IND_CCA_MakesAtMostQueries adv qH₁ qD₁ qH₂ qD₂) :
    IND_CCA_Advantage UTransform.runtime adv ≤
      2 * prf.prfAdvantage (UTransformSecurity.prfReduction adv) +
      2 * (((qH₁ + qH₂ + qD₁ + qD₂ + 1 : ℕ) : ℝ≥0∞) * δ) +
      2 * ((qD₁ : ℝ≥0∞) / (Fintype.card M : ℝ≥0∞)) +
      2 * (((2 * (qH₁ + qH₂) : ℕ) : ℝ≥0∞) * δ +
        ((2 * (qH₁ + qH₂) + 1 : ℕ) : ℝ≥0∞) *
          pke.OW_CPA_Advantage (indCcaOwCpaReduction pke qH₁ qH₂ adv)) := by
  classical
  let := Fintype.ofFinite R
  have hγ : pke.gammaSpread 1 := fun _ _ _ _ => prEvent_le_one _
  have hOW := TTransform.OW_PCVA_Advantage_le pke (qH₁ + qH₂) (qH₁ + qH₂) 0
    (UTransformSecurity.owPcaReduction adv)
    (UTransformSecurity.owPcaReduction_makesAtMostQueries adv hq) hδ hγ
  refine (UTransformSecurity.IND_CCA_Advantage_le hδ adv hq).trans ?_
  refine add_le_add (add_le_add (add_le_add le_rfl le_rfl) le_rfl) ?_
  exact mul_le_mul_of_nonneg_left
    (hOW.trans_eq (by unfold indCcaOwCpaReduction; push_cast; ring)) zero_le

end composed

end FujisakiOkamoto
