/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import VCVio.CryptoFoundations.AsymmEncAlg.INDCPA.Oracle
public import VCVio.CryptoFoundations.FujisakiOkamoto.Defs
public import VCVio.OracleComp.Coercions.Add.Basic
public import VCVio.OracleComp.HasQuery.Morphism
public import VCVio.OracleComp.QueryTracking.QueryCost
public import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
public import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation
public import VCVio.OracleComp.ProbCompLift
public import PolyFun.Control.Monad.Measure.SemanticsVia
public import VCVio.EvalDist.Defs.Measure.Core
public import ToMathlib.MeasureTheory.Measure.GiryMonad
import VCVio.OracleComp.QueryTracking.RandomOracle.CachePartial

/-!
# Fujisaki-Okamoto T Transform

This file defines the derandomizing T transform:

- coins are derived from a random oracle on the plaintext
- decryption re-derives the coins and checks re-encryption

In the random oracle model, the OW-PCVA game for the T transform decrypts its challenge
correctly except with the correctness error of the underlying scheme
(`TTransform.OW_PCVA_DecryptionError_le`). The usual win condition and that of HHK17 therefore
differ by at most that error (`TTransform.absDiff_OW_PCVA_Advantage_le`).

## References

* [HHK17] D. Hofheinz, K. Hövelmanns, E. Kiltz, *A Modular Analysis of the Fujisaki-Okamoto
  Transformation*, TCC 2017, [ePrint 2017/604](https://eprint.iacr.org/2017/604), November 2, 2021
  revision: Theorem 3.1.
-/

@[expose] public section


open OracleComp OracleSpec ENNReal

universe u v

namespace TTransform

/-- The full oracle world for the T-transform: unrestricted public randomness plus a random oracle
mapping plaintexts to encryption coins. -/
abbrev oracleSpec (M R : Type) :=
  unifSpec + (M →ₒ R)

/-- Cache state for the T-transform's lazy coins oracle. -/
abbrev QueryCache (M R : Type) :=
  (M →ₒ R).QueryCache

/-- Query implementation for the T-transform hash oracle. -/
def queryImpl {M R : Type} [DecidableEq M] [SampleableType R] :
    QueryImpl (M →ₒ R) (StateT (QueryCache M R) ProbComp) :=
  randomOracle

end TTransform

open TTransform

variable {M PK SK R C : Type}

/-- Decryption for the T transform: decrypt deterministically, then re-query the coins oracle and
check that re-encryption reproduces the ciphertext. -/
def TTransform.decrypt {m : Type → Type v} [Monad m]
    (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C)
    [DecidableEq C] [HasQuery (M →ₒ R) m] (pk : PK) (sk : SK) (c : C) :
    m (Option M) := do
  match pke.decrypt sk c with
  | none => return none
  | some msg =>
      let r ← HasQuery.query (spec := (M →ₒ R)) msg
      return if pke.encrypt pk msg r = c then some msg else none

/-- The HHK17 T transform, realized as a monadic `AsymmEncAlg` in the random-oracle world
`unifSpec + (M →ₒ R)`. -/
def TTransform {m : Type → Type v} [Monad m]
    (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C)
    [DecidableEq C]
    [MonadLiftT ProbComp m] [HasQuery (M →ₒ R) m] :
    AsymmEncAlg m M PK (PK × SK) C where
  keygen := do
    let (pk, sk) ← (monadLift pke.keygen : m (PK × SK))
    return (pk, (pk, sk))
  encrypt pk msg := do
    let r ← HasQuery.query (spec := (M →ₒ R)) msg
    return pke.encrypt pk msg r
  decrypt | (pk, sk), c => TTransform.decrypt pke pk sk c

section naturality

variable [DecidableEq C]

variable {m : Type → Type u} [Monad m]
  {n : Type → Type v} [Monad n]
  [MonadLiftT ProbComp m] [MonadLiftT ProbComp n]
  [HasQuery (M →ₒ R) m] [HasQuery (M →ₒ R) n]

/-- The T-transform is natural in any oracle-semantics morphism that preserves both the
plaintext-to-coins query capability and the distinguished lift of `ProbComp`. -/
theorem map_construction
    (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C)
    (F : HasQuery.QueryHom (M →ₒ R) m n)
    (hLift : HasQuery.PreservesProbCompLift (m := m) (n := n) F.toMonadHom) :
    (TTransform (m := m) pke).map F.toMonadHom =
      TTransform (m := n) pke := by
  cases pke with
  | mk keygen encrypt decrypt =>
      apply AsymmEncAlg.ext
      · simp [AsymmEncAlg.map, TTransform, hLift keygen]
      · funext pk msg
        simp [AsymmEncAlg.map, TTransform]
      · funext x c
        cases hdec : decrypt x.2 c <;>
          simp [AsymmEncAlg.map, TTransform, TTransform.decrypt, hdec]

end naturality

section costAccounting

variable [DecidableEq C]

variable {m : Type → Type u} [Monad m] [LawfulMonad m]
  [MonadLiftT ProbComp m]

/-- T-transform encryption incurs exactly the weighted cost assigned to the single coins-oracle
query on `msg`. -/
theorem encrypt_usesExactQueryCost {ω : Type} [AddMonoid ω]
    (runtime : QueryImpl (M →ₒ R) m)
    (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C)
    (pk : PK) (msg : M) (costFn : M → ω) :
    QueryCost[ (TTransform pke).encrypt pk msg in runtime by costFn ] = costFn msg := by
  simp [HasQuery.UsesCostExactly, HasQuery.Program.withAddCost, TTransform]

/-- T-transform encryption has expected weighted query cost equal to the weight of querying
`msg`. -/
theorem encrypt_expectedQueryCost_eq {ω : Type} [MeasurableSpace ω] [AddMonoid ω]
    [EvalDistSemantics m] [LawfulEvalDistSemantics m]
    (runtime : QueryImpl (M →ₒ R) m)
    (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C)
    (pk : PK) (msg : M) (costFn : M → ω) (val : ω → ENNReal) (hval : Measurable val)
    [MeasureTheory.IsProbabilityMeasure 𝒟[HasQuery.queryCostDist
      (fun [HasQuery (M →ₒ R) (AddWriterT ω m)] ↦
        (TTransform pke).encrypt pk msg) runtime costFn]] :
    ExpectedQueryCost[
      (TTransform pke).encrypt pk msg in runtime by costFn using val
    ] = val (costFn msg) :=
  HasQuery.expectedQueryCost_eq_of_usesCostExactly
    (encrypt_usesExactQueryCost runtime pke pk msg costFn) hval

/-- T-transform encryption makes exactly one hash-oracle query under unit-cost instrumentation. -/
theorem encrypt_usesExactlyOneQuery
    (runtime : QueryImpl (M →ₒ R) m)
    (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C)
    (pk : PK) (msg : M) :
    Queries[ (TTransform pke).encrypt pk msg in runtime ] = 1 := by
  simpa [HasQuery.UsesExactlyQueries] using
    encrypt_usesExactQueryCost (ω := ℕ) runtime pke pk msg fun _ => 1

/-- If deterministic decryption fails immediately, the T-transform incurs zero weighted
query cost. -/
theorem decrypt_usesZeroQueryCost_of_decrypt_eq_none {ω : Type} [AddMonoid ω]
    (runtime : QueryImpl (M →ₒ R) m)
    (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C)
    (pk : PK) (sk : SK) (c : C) (costFn : M → ω)
    (hdec : pke.decrypt sk c = none) :
    QueryCost[ (TTransform pke).decrypt (pk, sk) c in runtime by costFn ] = 0 := by
  simp [HasQuery.UsesCostExactly, HasQuery.Program.withAddCost, TTransform,
    TTransform.decrypt, hdec]

/-- If deterministic decryption fails immediately, the T-transform has expected weighted query
cost equal to the valuation of zero. -/
theorem decrypt_expectedQueryCost_eq_zero_of_decrypt_eq_none {ω : Type}
    [MeasurableSpace ω] [AddMonoid ω] [EvalDistSemantics m] [LawfulEvalDistSemantics m]
    (runtime : QueryImpl (M →ₒ R) m)
    (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C)
    (pk : PK) (sk : SK) (c : C) (costFn : M → ω)
    (val : ω → ENNReal) (hval : Measurable val)
    (hdec : pke.decrypt sk c = none) :
    ExpectedQueryCost[
      (TTransform pke).decrypt (pk, sk) c in runtime by costFn using val
    ] = val 0 := by
  simpa only [HasQuery.expectedQueryCost, HasQuery.Program.withAddCost, TTransform,
    TTransform.decrypt, hdec] using AddWriterT.expectedCost_pure (none : Option M) val hval

/-- If deterministic decryption returns a message, the T-transform incurs exactly the weighted
cost of querying that message to re-derive the coins. -/
theorem decrypt_usesExactQueryCost_of_decrypt_eq_some {ω : Type} [AddMonoid ω]
    (runtime : QueryImpl (M →ₒ R) m)
    (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C)
    (pk : PK) (sk : SK) (c : C) (costFn : M → ω) {msg : M}
    (hdec : pke.decrypt sk c = some msg) :
    QueryCost[ (TTransform pke).decrypt (pk, sk) c in runtime by costFn ] = costFn msg := by
  simp [HasQuery.UsesCostExactly, HasQuery.Program.withAddCost, TTransform,
    TTransform.decrypt, hdec]

/-- If deterministic decryption returns a message, the T-transform has expected weighted query
cost equal to the weight of querying that message. -/
theorem decrypt_expectedQueryCost_eq_of_decrypt_eq_some {ω : Type} [MeasurableSpace ω]
    [AddMonoid ω] [EvalDistSemantics m] [LawfulEvalDistSemantics m]
    (runtime : QueryImpl (M →ₒ R) m)
    (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C)
    (pk : PK) (sk : SK) (c : C) (costFn : M → ω)
    (val : ω → ENNReal) (hval : Measurable val) {msg : M}
    (hdec : pke.decrypt sk c = some msg)
    [MeasureTheory.IsProbabilityMeasure 𝒟[HasQuery.queryCostDist
      (fun [HasQuery (M →ₒ R) (AddWriterT ω m)] ↦
        (TTransform pke).decrypt (pk, sk) c) runtime costFn]] :
    ExpectedQueryCost[
      (TTransform pke).decrypt (pk, sk) c in runtime by costFn using val
    ] = val (costFn msg) :=
  HasQuery.expectedQueryCost_eq_of_usesCostExactly
    (decrypt_usesExactQueryCost_of_decrypt_eq_some runtime pke pk sk c costFn hdec) hval

/-- If deterministic decryption fails immediately, the T-transform makes no hash-oracle
queries. -/
theorem decrypt_usesNoQueries_of_decrypt_eq_none
    (runtime : QueryImpl (M →ₒ R) m)
    (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C)
    (pk : PK) (sk : SK) (c : C)
    (hdec : pke.decrypt sk c = none) :
    Queries[ (TTransform pke).decrypt (pk, sk) c in runtime ] = 0 := by
  simpa [HasQuery.UsesExactlyQueries] using
    decrypt_usesZeroQueryCost_of_decrypt_eq_none (ω := ℕ) runtime pke pk sk c (fun _ => 1) hdec

/-- If deterministic decryption returns a message, the T-transform makes exactly one
hash-oracle query to re-derive the coins. -/
theorem decrypt_usesExactlyOneQuery_of_decrypt_eq_some
    (runtime : QueryImpl (M →ₒ R) m)
    (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C)
    (pk : PK) (sk : SK) (c : C) {msg : M}
    (hdec : pke.decrypt sk c = some msg) :
    Queries[ (TTransform pke).decrypt (pk, sk) c in runtime ] = 1 := by
  simpa [HasQuery.UsesExactlyQueries] using
    decrypt_usesExactQueryCost_of_decrypt_eq_some (ω := ℕ) runtime pke pk sk c (fun _ => 1) hdec

/-- T-transform decryption makes at most one hash-oracle query under unit-cost instrumentation. -/
theorem decrypt_usesAtMostOneQuery [MonadAttach m] [ExactMonadAttach m]
    (runtime : QueryImpl (M →ₒ R) m)
    (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C)
    (pk : PK) (sk : SK) (c : C) :
    Queries[ (TTransform pke).decrypt (pk, sk) c in runtime ] ≤ 1 := by
  cases hdec : pke.decrypt sk c with
  | none =>
      exact HasQuery.usesAtMostQueries_of_usesExactlyQueries
        (decrypt_usesNoQueries_of_decrypt_eq_none runtime pke pk sk c hdec) (Nat.zero_le 1)
  | some msg =>
      exact HasQuery.usesAtMostQueries_of_usesExactlyQueries
        (decrypt_usesExactlyOneQuery_of_decrypt_eq_some runtime pke pk sk c hdec) le_rfl

end costAccounting

namespace TTransform

/-- Runtime bundle for the T-transform random-oracle world. -/
noncomputable def runtime
    [DecidableEq M] [SampleableType R] :
    ProbCompRuntime (OracleComp (TTransform.oracleSpec M R)) :=
  ProbCompRuntime.rom (M →ₒ R)

/-- Structural query bound for T-transform OW-PCVA adversaries: uniform-sampling queries are
unrestricted, while `qH`, `qP`, and `qV` bound the hash, plaintext-checking, and validity
oracles respectively.

Defined as the conjunction of three predicate-targeted query bounds `IsQueryBoundP`, one per
counted oracle. Because the three index predicates are pairwise disjoint, this conjunction is
equivalent to a single-vector `IsQueryBound` over the combined per-oracle budget. -/
def OW_PCVA_Adversary.MakesAtMostQueries
    {M PK SK R C : Type} [DecidableEq C]
    {pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C}
    (adversary : OW_PCVA_Adversary
      (TTransform (m := OracleComp (TTransform.oracleSpec M R)) pke)) (qH qP qV : ℕ) : Prop :=
  ∀ pk cStar,
    (adversary pk cStar).IsQueryBoundP (· matches .inl (.inr _)) qH ∧
    (adversary pk cStar).IsQueryBoundP (· matches .inr (.inl _)) qP ∧
    (adversary pk cStar).IsQueryBoundP (· matches .inr (.inr _)) qV

/-! ## Decryption error of the challenge

In the OW-PCVA game for `TTransform pke` in the random oracle model, the challenge coins
`G(msg)` are cached before the adversary runs and the lazy oracle never overwrites a cached entry.
The challenge ciphertext therefore decrypts to the challenge message exactly when the underlying
scheme decrypts it correctly, which `deltaCorrectPerMessage` bounds. -/

/-- For a per-message `δ`-correct scheme, the challenge of the OW-PCVA game for the T transform
fails to decrypt to the challenge message with probability at most `δ`. The game runs in the random
oracle model, and the bound holds for every adversary. It is the gap between the two win
conditions in HHK17, Theorem 3.1. -/
theorem OW_PCVA_DecryptionError_le [DecidableEq M] [SampleableType M] [SampleableType R]
    [DecidableEq C] {pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C} {δ : ℝ≥0∞}
    (hδ : pke.deltaCorrectPerMessage δ)
    (adversary : OW_PCVA_Adversary
      (TTransform (m := OracleComp (TTransform.oracleSpec M R)) pke)) :
    OW_PCVA_DecryptionError TTransform.runtime adversary ≤ δ := by
  let tt := TTransform (m := OracleComp (TTransform.oracleSpec M R)) pke
  -- The prefix samples the key pair, the challenge message and its coins `G(msg)`.
  let pre : OracleComp (TTransform.oracleSpec M R) ((PK × (PK × SK)) × M × R) := do
    let ks ← tt.keygen
    let msg ← TTransform.runtime.liftProbComp ($ᵗ M)
    let r ← HasQuery.query (spec := (M →ₒ R)) msg
    return (ks, msg, r)
  let rest : (PK × (PK × SK)) × M × R → OracleComp (TTransform.oracleSpec M R) Bool := fun z => do
    let cStar := pke.encrypt z.1.1 z.2.1 z.2.2
    let _ ← simulateQ (OW_PCVA_queryImpl tt z.1.2 cStar) (adversary z.1.1 cStar)
    let dec ← tt.decrypt z.1.2 cStar
    return decide (dec ≠ some z.2.1)
  have hexp : OW_PCVA_DecryptionErrorExperiment TTransform.runtime adversary = pre >>= rest := by
    simp only [OW_PCVA_DecryptionErrorExperiment, pre, rest, tt, TTransform, monad_norm]
  have hlift : ∀ {α : Type} (x : ProbComp α),
      TTransform.runtime.liftProbComp.toFun α x =
        (liftM x : OracleComp (TTransform.oracleSpec M R) α) := fun _ => rfl
  have hpre : (simulateQ (M →ₒ R).romImpl pre).run ∅ = (do
      let ks ← pke.keygen
      let msg ← $ᵗ M
      let r ← $ᵗ R
      return (((ks.1, ks.1, ks.2), msg, r), (∅ : (M →ₒ R).QueryCache).cacheQuery msg r)) := by
    simp only [pre, tt, TTransform, simulateQ_bind, StateT.run_bind, simulateQ_pure, hlift,
      show (monadLift pke.keygen : OracleComp (TTransform.oracleSpec M R) _) = liftM pke.keygen
        from rfl, simulateQ_romImpl_liftM_run, roSim.simulateQ_HasQuery_query,
      randomOracle.run_eq, StateT.run_pure, monad_norm, Function.comp_apply, pure_bind,
      QueryCache.empty_apply]
  rw [OW_PCVA_DecryptionError, hexp, TTransform.runtime, ProbCompRuntime.rom_evalDist,
    simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind, ← prEvent_eq_evalDist_singleton,
    map_bind]
  refine le_trans (prEvent_bind_mono_of_support _ _
    (fun a => pure (pke.decrypt a.1.1.2.2 (pke.encrypt a.1.1.1 a.1.2.1 a.1.2.2) ≠
      some a.1.2.1)) fun a ha => ?_) ?_
  · rw [hpre] at ha
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at ha
    obtain ⟨ks, -, msg, -, r, -, rfl⟩ := ha
    by_cases hdec : pke.decrypt ks.2 (pke.encrypt ks.1 msg r) = some msg
    · -- The adversary only extends the cache, so decryption re-derives the challenge coins.
      refine le_of_eq_of_le ((prEvent_eq_zero_iff _ _).2 fun b hb => ?_) zero_le
      rw [support_map] at hb
      obtain ⟨z, hz, rfl⟩ := hb
      simp only [rest, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
      obtain ⟨u, hu, hz⟩ := hz
      have hcache : u.2 msg = some r :=
        OracleComp.le_snd_of_mem_support_run_unifFwdImpl_add_withCaching uniformSampleImpl _ hu
          (QueryCache.cacheQuery_self _ _ _)
      simp only [tt, TTransform, TTransform.decrypt, hdec, Prod.mk.eta, bind_pure_comp,
        HasQuery.instOfMonadLift_query, simulateQ_map, roSim.simulateQ_liftM_spec_query,
        QueryImpl.withCaching_apply, uniformSampleImpl_apply, map_bind, StateT.run_bind,
        StateT.run_get, StateT.run_map, pure_bind, hcache, StateT.run_pure, map_pure,
        ↓reduceIte, MonadAttach.support_pure, Set.mem_singleton_iff, ne_eq, decide_not,
        simulateQ_pure, exists_eq_left, decide_true, Bool.not_true] at hz
      simp [hz]
    · simp only [hdec, ne_eq, not_false_eq_true]
      exact (prEvent_le_one _).trans (by simp)
  · have h := pke.prEvent_decrypt_ne_le hδ fun _ _ _ => (pure () : ProbComp Unit)
    simp only [map_pure] at h
    refine le_of_eq_of_le ?_ h
    rw [hpre]
    simp only [monad_norm]

/-- **HHK17, p. 8, for the T transform.** For a per-message `δ`-correct scheme, the usual
OW-PCVA advantage against `TTransform pke` in the random oracle model is at most its OW-PCVA
advantage of HHK17, Definition 2.1, plus `δ`. -/
theorem OW_PCVA_Advantage_le_PcoAdvantage_add [DecidableEq M] [SampleableType M]
    [SampleableType R] [DecidableEq C] {pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C}
    {δ : ℝ≥0∞} (hδ : pke.deltaCorrectPerMessage δ)
    (adversary : OW_PCVA_Adversary
      (TTransform (m := OracleComp (TTransform.oracleSpec M R)) pke)) :
    OW_PCVA_Advantage TTransform.runtime adversary ≤
      OW_PCVA_PcoAdvantage TTransform.runtime adversary + δ :=
  (_root_.OW_PCVA_Advantage_le_PcoAdvantage_add TTransform.runtime adversary
    (OW_PCVA_Advantage_withStateOracle_eq (M →ₒ R).randomOracle ∅ adversary).le).trans
    (add_le_add le_rfl (OW_PCVA_DecryptionError_le hδ adversary))

/-- **HHK17, p. 8, for the T transform.** For a per-message `δ`-correct scheme, the OW-PCVA
advantage of HHK17, Definition 2.1, against `TTransform pke` in the random oracle model is at
most its usual OW-PCVA advantage plus `δ`. -/
theorem OW_PCVA_PcoAdvantage_le_Advantage_add [DecidableEq M] [SampleableType M]
    [SampleableType R] [DecidableEq C] {pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C}
    {δ : ℝ≥0∞} (hδ : pke.deltaCorrectPerMessage δ)
    (adversary : OW_PCVA_Adversary
      (TTransform (m := OracleComp (TTransform.oracleSpec M R)) pke)) :
    OW_PCVA_PcoAdvantage TTransform.runtime adversary ≤
      OW_PCVA_Advantage TTransform.runtime adversary + δ :=
  (_root_.OW_PCVA_PcoAdvantage_le_Advantage_add TTransform.runtime adversary
    (OW_PCVA_Advantage_withStateOracle_eq (M →ₒ R).randomOracle ∅ adversary).ge).trans
    (add_le_add le_rfl (OW_PCVA_DecryptionError_le hδ adversary))

/-- **HHK17, p. 8, for the T transform.** For a per-message `δ`-correct scheme, the usual
OW-PCVA advantage against `TTransform pke` in the random oracle model and its OW-PCVA advantage
of HHK17, Definition 2.1, differ by at most `δ`. -/
theorem absDiff_OW_PCVA_Advantage_le [DecidableEq M] [SampleableType M] [SampleableType R]
    [DecidableEq C] {pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C} {δ : ℝ≥0∞}
    (hδ : pke.deltaCorrectPerMessage δ)
    (adversary : OW_PCVA_Adversary
      (TTransform (m := OracleComp (TTransform.oracleSpec M R)) pke)) :
    ENNReal.absDiff (OW_PCVA_Advantage TTransform.runtime adversary)
      (OW_PCVA_PcoAdvantage TTransform.runtime adversary) ≤ δ :=
  ENNReal.absDiff_le_iff.2 ⟨OW_PCVA_Advantage_le_PcoAdvantage_add hδ adversary,
    OW_PCVA_PcoAdvantage_le_Advantage_add hδ adversary⟩

end TTransform
