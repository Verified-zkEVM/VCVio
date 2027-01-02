/-
Copyright (c) 2026 Aleksei Voskresenskii. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksei Voskresenskii
-/

module

public import VCVio.CryptoFoundations.Asymptotics.PolyHybrid
public import VCVio.CryptoFoundations.Asymptotics.StatefulClosure
public import VCVio.CryptoFoundations.AsymmEncAlg.INDCPA.GenericLift
public import VCVio.Schemes.EncryptThenMac
public import VCVio.Schemes.HashAndMac
public import VCVio.Schemes.HashAndSign
public import VCVio.Schemes.MacFromPRF
public import VCVio.Schemes.MerkleDamgard
public import VCVio.Schemes.PRFEncryption

/-!
# Asymptotic security and realizability certificates for named reductions

This file wires the core reductions named in VCVio issue `#1563` to `SecurityGame.secureAgainst`,
`SecurityGame.secureAgainst_of_poly_hybrid_mean`, `IsPolyRealizableWithSilentOn`, and
continuation-free replay:

* **Hash-and-MAC & Hash-and-Sign:** UF-CMA and SUF-CMA `secureAgainst` transfer theorems, plus
  `IsPolyRealizableWithSilentOn` certificates for `HashAndMac.macReduction` and
  `HashAndSign.reductionMain` via `PolyFun`'s `IsPolyRealizableWithSilentOn.substitute_silent`.
* **Encrypt-then-MAC:** CCA `secureAgainst` transfer combining `cpaReduction` with a
  polynomial-length family of `forger` reductions via `secureAgainst_of_poly_hybrid_mean`.
* **MAC-from-PRF & PRF-encryption:** `secureAgainst` transfer theorems absorbing `1 / |R n|` and
  `q n * (q n - 1) / |R n|` into `negligible`.
* **Merkle–Damgård:** unkeyed and keyed `secureAgainst` transfer theorems carrying the explicit
  length-block injectivity premise `hEnc`, plus the linear-pass step bound for `collisionFinder`.
* **Multi-query IND-CPA replay (`IND_CPA_stepAdversary`):** continuation-free replay from recorded
  challenge answers and random coins (`IND_CPA_replay_eq_hybrid`), together with the corrected
  machine-step bound `total_replay_le_mul` (`≤ q * T`) and counterexample
  `no_eventual_query_squared_bound` showing why counting only queries fails.
-/

public section

universe u v

open OracleComp OracleSpec ENNReal Filter

/-! ## Replay-cost accounting (machine steps vs. query count) -/

namespace ReplayCost

/-- Counting only queries does not bound replay runtime: a deterministic program performing `n`
silent steps before its single query has `q(n) = 1` and replay cost `n + 1`. -/
@[expose] def queryCount (_n : ℕ) : ℕ := 1

/-- Replay runtime of the single-query program with `n` silent prefix steps. -/
@[expose] def replayCost (n : ℕ) : ℕ := n + 1

/-- No constant `C` eventually bounds `replayCost n` by `C * (queryCount n) ^ 2`. -/
theorem no_eventual_query_squared_bound :
    ¬ ∃ C N : ℕ, ∀ n : ℕ, N ≤ n → replayCost n ≤ C * (queryCount n) ^ 2 := by
  rintro ⟨C, N, h⟩
  have bad := h (max C N) (Nat.le_max_right C N)
  simp only [replayCost, queryCount, one_pow, Nat.mul_one] at bad
  exact (Nat.not_le_of_gt (Nat.lt_succ_of_le (Nat.le_max_left C N))) bad

/-- If each of `q` prefix replays takes at most `T` machine steps, their sum is at most `q * T`.
-/
theorem total_replay_le_mul (q T : ℕ) (cost : ℕ → ℕ)
    (h : ∀ i ∈ Finset.range q, cost i ≤ T) :
    (∑ i ∈ Finset.range q, cost i) ≤ q * T :=
  (Finset.sum_le_sum h).trans_eq (by simp)

/-- Including the original run of cost at most `T`, total work is at most `(q + 1) * T`. -/
theorem full_plus_replay_le_mul (q T : ℕ) (cost : ℕ → ℕ)
    (h : ∀ i ∈ Finset.range q, cost i ≤ T) :
    T + (∑ i ∈ Finset.range q, cost i) ≤ (q + 1) * T := by
  have hsum := total_replay_le_mul q T cost h
  rw [Nat.add_mul, one_mul, Nat.add_comm (q * T) T]
  exact Nat.add_le_add_left hsum T

end ReplayCost

/-! ## `HashAndMac` certificates -/

namespace HashAndMac

section Asymptotic

variable {D K T Kh M : ℕ → Type}
  [∀ n, DecidableEq (M n)] [∀ n, DecidableEq (D n)] [∀ n, DecidableEq (T n)]

/-- If the short-message MAC is SUF-CMA secure against `isPPTMac` and the hash family is keyed-CR
secure against `isPPTCR`, and `macReduction`/`crReduction` preserve those classes, then
`HashAndMac.scheme` is SUF-CMA secure against `isPPT`. -/
theorem strongUnforgeable_secureAgainst
    (mac : ∀ n, MacAlg ProbComp (D n) (K n) (T n))
    (H : ∀ n, CollisionResistance.KeyedHashFamily (Kh n) (M n) (D n))
    {Adv : Type}
    (adv : Adv → ∀ n, (scheme (mac n) (H n)).UnforgeableAdversary)
    {isPPT : Adv → Prop}
    {isPPTMac : (∀ n, (mac n).UnforgeableAdversary) → Prop}
    {isPPTCR : (∀ n, CollisionResistance.KeyedCRAdversary (Kh n) (M n)) → Prop}
    (hmac : ∀ A, isPPT A → isPPTMac (fun n => macReduction (mac n) (H n) (adv A n)))
    (hcr : ∀ A, isPPT A → isPPTCR (fun n => crReduction (mac n) (H n) (adv A n)))
    (hMacSec : (⟨fun B n => MacAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp (B n)⟩ :
      SecurityGame (∀ n, (mac n).UnforgeableAdversary)).secureAgainst isPPTMac)
    (hCRSec : (⟨fun B n => CollisionResistance.keyedCRAdvantage (H n) (B n)⟩ :
      SecurityGame (∀ n, CollisionResistance.KeyedCRAdversary (Kh n) (M n))).secureAgainst
        isPPTCR) :
    (⟨fun A n => MacAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp (adv A n)⟩ :
      SecurityGame Adv).secureAgainst isPPT := fun A hA =>
  negligible_of_le (fun n => strongUnforgeableAdvantage_le (mac n) (H n) (adv A n))
    (negligible_add (hMacSec _ (hmac A hA)) (hCRSec _ (hcr A hA)))

omit [∀ n, DecidableEq (T n)] in
/-- UF-CMA counterpart of `HashAndMac.strongUnforgeable_secureAgainst`. -/
theorem unforgeable_secureAgainst
    (mac : ∀ n, MacAlg ProbComp (D n) (K n) (T n))
    (H : ∀ n, CollisionResistance.KeyedHashFamily (Kh n) (M n) (D n))
    {Adv : Type}
    (adv : Adv → ∀ n, (scheme (mac n) (H n)).UnforgeableAdversary)
    {isPPT : Adv → Prop}
    {isPPTMac : (∀ n, (mac n).UnforgeableAdversary) → Prop}
    {isPPTCR : (∀ n, CollisionResistance.KeyedCRAdversary (Kh n) (M n)) → Prop}
    (hmac : ∀ A, isPPT A → isPPTMac (fun n => macReduction (mac n) (H n) (adv A n)))
    (hcr : ∀ A, isPPT A → isPPTCR (fun n => crReduction (mac n) (H n) (adv A n)))
    (hMacSec : (⟨fun B n => MacAlg.unforgeableAdvantage ProbCompRuntime.probComp (B n)⟩ :
      SecurityGame (∀ n, (mac n).UnforgeableAdversary)).secureAgainst isPPTMac)
    (hCRSec : (⟨fun B n => CollisionResistance.keyedCRAdvantage (H n) (B n)⟩ :
      SecurityGame (∀ n, CollisionResistance.KeyedCRAdversary (Kh n) (M n))).secureAgainst
        isPPTCR) :
    (⟨fun A n => MacAlg.unforgeableAdvantage ProbCompRuntime.probComp (adv A n)⟩ :
      SecurityGame Adv).secureAgainst isPPT := fun A hA =>
  negligible_of_le (fun n => unforgeableAdvantage_le (mac n) (H n) (adv A n))
    (negligible_add (hMacSec _ (hmac A hA)) (hCRSec _ (hcr A hA)))

end Asymptotic

section Realizability

open PFunctor PFunctor.DynSystem PFunctor.DynSystem.DynComputation

/-- Realizability certificate for `HashAndMac.macReduction`: composing the key sampler `H.keygen`,
the translated forger run along `translateLens unifSpec (H.hash s)`, and digesting the output
preserves `IsPolyRealizableWithSilentOn`. -/
theorem isPolyRealizableWithSilentOn_macReduction
    {D₀ K₀ T₀ Kh₀ M₀ : Type}
    [DecidableEq (unifSpec + (D₀ →ₒ T₀)).Domain]
    (mac : MacAlg ProbComp D₀ K₀ T₀) (H : CollisionResistance.KeyedHashFamily Kh₀ M₀ D₀)
    (adversary : (scheme mac H).UnforgeableAdversary)
    {C : StepClass.{0, v}} [P : C.HasProd] [S : C.HasSum] [O : C.HasOption]
    [C.HasSize] [C.IsDistributive] [C.IsPolySize] [C.HasOptionGetD]
    {unitRep : C.Str PUnit} {khRep : C.Str Kh₀} {mRep : C.Str M₀} {tRep : C.Str T₀}
    {dRep : C.Str D₀}
    {posM : C.Str ((unifSpec + (M₀ →ₒ T₀)).toPFunctor + y.{0, 0}).A}
    {idxM : C.Str ((unifSpec + (M₀ →ₒ T₀)).toPFunctor + y.{0, 0}).Idx}
    {posD : C.Str ((unifSpec + (D₀ →ₒ T₀)).toPFunctor + y.{0, 0}).A}
    {idxD : C.Str ((unifSpec + (D₀ →ₒ T₀)).toPFunctor + y.{0, 0}).Idx}
    {allows : ∀ pos, (unifSpec + (D₀ →ₒ T₀)).toPFunctor.B pos → Prop}
    (hkey : IsPolyRealizableWithSilentOn C
      ⟨unitRep, khRep, posD, idxD⟩ allows Set.univ
      fun _ => (H.keygen.liftComp (unifSpec + (D₀ →ₒ T₀)) :
        OracleComp (unifSpec + (D₀ →ₒ T₀)) Kh₀))
    (hadv : IsPolyRealizableWithSilentOn C
      ⟨khRep, P.prod mRep tRep, posD, idxD⟩ allows Set.univ
      fun s => adversary.main.mapLens (translateLens unifSpec (H.hash s)))
    (hhash : C.Hom (P.prod khRep mRep) dRep fun x => H.hash x.1 x.2) :
    IsPolyRealizableWithSilentOn C
      ⟨unitRep, P.prod dRep tRep, posD, idxD⟩ allows Set.univ
      fun _ => (macReduction mac H adversary).main := by
  have _ := (posM, idxM)
  have hbody : IsPolyRealizableWithSilentOn C
      ⟨P.prod khRep unitRep, P.prod dRep tRep, posD, idxD⟩ allows Set.univ
      fun x => (adversary.main.mapLens (translateLens unifSpec (H.hash x.1))) >>=
        fun z => pure (H.hash x.1 z.1, z.2) :=
    ((hadv.precomp (P.fst_mem khRep unitRep)).bindWith (outRep := P.prod dRep tRep)
      (isPolyRealizableWithSilentOn_ofFn (P.pair_mem
        (C.comp_mem (P.pair_mem
          (C.comp_mem (P.snd_mem _ _) (P.fst_mem khRep unitRep))
          (C.comp_mem (P.fst_mem _ _) (P.fst_mem mRep tRep))) hhash)
        (C.comp_mem (P.fst_mem _ _) (P.snd_mem mRep tRep))))).mono fun _ _ => Set.mem_univ _
  exact (hkey.bindWith (outRep := P.prod dRep tRep)
    (next := fun _ s => (adversary.main.mapLens (translateLens unifSpec (H.hash s))) >>=
      fun z => pure (H.hash s z.1, z.2))
    (hbody.mono fun _ _ => Set.mem_univ _)).congr fun _ => rfl

end Realizability

end HashAndMac

/-! ## `HashAndSign` certificates -/

namespace HashAndSign

section Asymptotic

variable {D PK SK S Kh M : ℕ → Type}
  [∀ n, DecidableEq (M n)] [∀ n, DecidableEq (D n)]

/-- EUF-CMA `secureAgainst` transfer for `HashAndSign.scheme`. -/
theorem unforgeable_secureAgainst
    (sig : ∀ n, SignatureAlg ProbComp (D n) (PK n) (SK n) (S n))
    (H : ∀ n, CollisionResistance.KeyedHashFamily (Kh n) (M n) (D n))
    {Adv : Type}
    (adv : Adv → ∀ n, (scheme (sig n) (H n)).UnforgeableAdversary)
    {isPPT : Adv → Prop}
    {isPPTSig : (∀ n, (sig n).UnforgeableAdversary) → Prop}
    {isPPTCR : (∀ n, CollisionResistance.KeyedCRAdversary (Kh n) (M n)) → Prop}
    (hsig : ∀ A, isPPT A → isPPTSig (fun n => sigReduction (sig n) (H n) (adv A n)))
    (hcr : ∀ A, isPPT A → isPPTCR (fun n => crReduction (sig n) (H n) (adv A n)))
    (hSigSec : (⟨fun B n => SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp (B n)⟩ :
      SecurityGame (∀ n, (sig n).UnforgeableAdversary)).secureAgainst isPPTSig)
    (hCRSec : (⟨fun B n => CollisionResistance.keyedCRAdvantage (H n) (B n)⟩ :
      SecurityGame (∀ n, CollisionResistance.KeyedCRAdversary (Kh n) (M n))).secureAgainst
        isPPTCR) :
    (⟨fun A n => SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp (adv A n)⟩ :
      SecurityGame Adv).secureAgainst isPPT := fun A hA =>
  negligible_of_le (fun n => unforgeableAdvantage_le (sig n) (H n) (adv A n))
    (negligible_add (hSigSec _ (hsig A hA)) (hCRSec _ (hcr A hA)))

/-- SUF-CMA `secureAgainst` transfer for `HashAndSign.scheme`. -/
theorem strongUnforgeable_secureAgainst
    (sig : ∀ n, SignatureAlg ProbComp (D n) (PK n) (SK n) (S n))
    (H : ∀ n, CollisionResistance.KeyedHashFamily (Kh n) (M n) (D n))
    {Adv : Type}
    (adv : Adv → ∀ n, (scheme (sig n) (H n)).StrongUnforgeableAdversary)
    {isPPT : Adv → Prop}
    {isPPTSig : (∀ n, (sig n).StrongUnforgeableAdversary) → Prop}
    {isPPTCR : (∀ n, CollisionResistance.KeyedCRAdversary (Kh n) (M n)) → Prop}
    (hsig : ∀ A, isPPT A → isPPTSig (fun n => strongSigReduction (sig n) (H n) (adv A n)))
    (hcr : ∀ A, isPPT A → isPPTCR (fun n => strongCRReduction (sig n) (H n) (adv A n)))
    (hSigSec : (⟨fun B n =>
        SignatureAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp (B n)⟩ :
      SecurityGame (∀ n, (sig n).StrongUnforgeableAdversary)).secureAgainst isPPTSig)
    (hCRSec : (⟨fun B n => CollisionResistance.keyedCRAdvantage (H n) (B n)⟩ :
      SecurityGame (∀ n, CollisionResistance.KeyedCRAdversary (Kh n) (M n))).secureAgainst
        isPPTCR) :
    (⟨fun A n => SignatureAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp (adv A n)⟩ :
      SecurityGame Adv).secureAgainst isPPT := fun A hA =>
  negligible_of_le (fun n => strongUnforgeableAdvantage_le (sig n) (H n) (adv A n))
    (negligible_add (hSigSec _ (hsig A hA)) (hCRSec _ (hcr A hA)))

end Asymptotic

end HashAndSign

/-! ## `EncryptThenMac` asymptotic CCA certificate -/

namespace EncryptThenMac

/-- CCA `secureAgainst` transfer for `EncryptThenMac.scheme` with polynomially many decryption
queries `q n ≤ p.eval n`: combines CPA security of `cpaReduction` with SUF-CMA security of the
`forger` family via `SecurityGame.secureAgainst_of_poly_hybrid_mean`. -/
theorem IND_CCA_secureAgainst
    {M Ke C Km T Λ : ℕ → Type}
    [∀ n, Inhabited (C n)] [∀ n, Inhabited (T n)] [∀ n, DecidableEq (Λ n)]
    [∀ n, DecidableEq (C n)] [∀ n, DecidableEq (T n)]
    (enc : ∀ n, SymmEncAlg ProbComp (M n) (Ke n) (C n))
    (mac : ∀ n, MacAlg ProbComp (C n) (Km n) (T n))
    (vf : ∀ n, Km n → C n → T n → Bool)
    (hvf : ∀ n k c t, (mac n).verify k c t = pure (vf n k c t))
    (leak : ∀ n, M n → Λ n)
    {Adv : Type}
    (adv : Adv → ∀ n, (scheme (enc n) (mac n)).IND_CCA_Adversary)
    {isPPT : Adv → Prop}
    {isPPTCPA : (∀ n, (enc n).IND_CPA_Adversary) → Prop}
    {isPPTMAC : (∀ n, (mac n).UnforgeableAdversary) → Prop}
    {q : ℕ → ℕ} {p : Polynomial ℕ}
    (hq : ∀ n, q n ≤ p.eval n)
    (hAdvQ : ∀ A, isPPT A → ∀ n, (adv A n).MakesAtMostDecryptionQueries (q n))
    (hCPA : ∀ A, isPPT A → isPPTCPA (fun n => cpaReduction (enc n) (mac n) (adv A n)))
    (avgForger : Adv → ∀ n, (mac n).UnforgeableAdversary)
    (hForgerPPT : ∀ A, isPPT A → isPPTMAC (avgForger A))
    (hForgerMean : ∀ A, isPPT A → ∀ n, 0 < q n →
      (∑ j ∈ Finset.range (q n),
        (MacAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp
            (forger (enc n) (mac n) (leak n) (adv A n) true j) +
          MacAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp
            (forger (enc n) (mac n) (leak n) (adv A n) false j))) ≤
        (q n : ℝ≥0∞) * MacAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp
          (avgForger A n))
    (hCPASec : (⟨fun B n => (enc n).IND_CPA_Advantage ProbCompRuntime.probComp (leak n) (B n)⟩ :
      SecurityGame (∀ n, (enc n).IND_CPA_Adversary)).secureAgainst isPPTCPA)
    (hMACSec : (⟨fun B n => MacAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp (B n)⟩ :
      SecurityGame (∀ n, (mac n).UnforgeableAdversary)).secureAgainst isPPTMAC) :
    (⟨fun A n => (scheme (enc n) (mac n)).IND_CCA_Advantage ProbCompRuntime.probComp (leak n)
        (adv A n)⟩ : SecurityGame Adv).secureAgainst isPPT :=
  SecurityGame.secureAgainst_of_poly_hybrid_mean
    (g₀ := ⟨fun A n => (enc n).IND_CPA_Advantage ProbCompRuntime.probComp (leak n)
      (cpaReduction (enc n) (mac n) (adv A n))⟩)
    (g' := ⟨fun B n => MacAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp (B n)⟩)
    (reduce := avgForger)
    (ε := fun A n j =>
      MacAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp
          (forger (enc n) (mac n) (leak n) (adv A n) true j) +
        MacAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp
          (forger (enc n) (mac n) (leak n) (adv A n) false j))
    hq hForgerPPT
    (fun A hA n => IND_CCA_Advantage_le (enc n) (mac n) (vf n) (hvf n) (leak n) (adv A n)
      (hAdvQ A hA n))
    hForgerMean
    (fun A hA => hCPASec _ (hCPA A hA))
    hMACSec

end EncryptThenMac

/-! ## `PRFScheme.toMacAlg` and `PRFEncryption` certificates -/

namespace PRFScheme

/-- UF-CMA `secureAgainst` transfer for `PRFScheme.toMacAlg`. -/
theorem toMacAlg_uf_cma_secureAgainst
    {K D R : ℕ → Type}
    [∀ n, DecidableEq (D n)] [∀ n, DecidableEq (R n)]
    [∀ n, SampleableType (R n)] [∀ n, Fintype (R n)]
    (prf : ∀ n, PRFScheme (K n) (D n) (R n))
    {Adv : Type}
    (adv : Adv → ∀ n, (prf n).toMacAlg.UnforgeableAdversary)
    {isPPT : Adv → Prop}
    {isPPTPRF : (∀ n, PRFAdversary (D n) (R n)) → Prop}
    (hred : ∀ A, isPPT A → isPPTPRF (fun n => macToPRFReduction (prf n) (adv A n)))
    (hCard : negligible fun n => (Fintype.card (R n) : ℝ≥0∞)⁻¹)
    (hPRFSec : (⟨fun B n => (prf n).prfAdvantage (B n)⟩ :
      SecurityGame (∀ n, PRFAdversary (D n) (R n))).secureAgainst isPPTPRF) :
    (⟨fun A n => MacAlg.unforgeableAdvantage ProbCompRuntime.probComp (adv A n)⟩ :
      SecurityGame Adv).secureAgainst isPPT := fun A hA =>
  negligible_of_le (fun n => prf_implies_uf_cma (prf n) (adv A n))
    (negligible_add (hPRFSec _ (hred A hA)) hCard)

/-- SUF-CMA `secureAgainst` transfer for `PRFScheme.toMacAlg`. -/
theorem toMacAlg_suf_cma_secureAgainst
    {K D R : ℕ → Type}
    [∀ n, DecidableEq (D n)] [∀ n, DecidableEq (R n)]
    [∀ n, SampleableType (R n)] [∀ n, Fintype (R n)]
    (prf : ∀ n, PRFScheme (K n) (D n) (R n))
    {Adv : Type}
    (adv : Adv → ∀ n, (prf n).toMacAlg.UnforgeableAdversary)
    {isPPT : Adv → Prop}
    {isPPTPRF : (∀ n, PRFAdversary (D n) (R n)) → Prop}
    (hred : ∀ A, isPPT A → isPPTPRF (fun n => macToPRFReduction (prf n) (adv A n)))
    (hCard : negligible fun n => (Fintype.card (R n) : ℝ≥0∞)⁻¹)
    (hPRFSec : (⟨fun B n => (prf n).prfAdvantage (B n)⟩ :
      SecurityGame (∀ n, PRFAdversary (D n) (R n))).secureAgainst isPPTPRF) :
    (⟨fun A n => MacAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp (adv A n)⟩ :
      SecurityGame Adv).secureAgainst isPPT := fun A hA =>
  negligible_of_le (fun n => prf_implies_suf_cma (prf n) (adv A n))
    (negligible_add (hPRFSec _ (hred A hA)) hCard)

end PRFScheme

namespace PRFEncryption

/-- Multi-message IND-CPA `secureAgainst` transfer for `PRFEncryption.scheme`. -/
theorem IND_CPA_secureAgainst
    {K R M Λ : ℕ → Type}
    [∀ n, SampleableType (R n)] [∀ n, Fintype (R n)] [∀ n, DecidableEq (R n)]
    [∀ n, SampleableType (M n)] [∀ n, AddCommGroup (M n)] [∀ n, DecidableEq (Λ n)]
    (prf : ∀ n, PRFScheme (K n) (R n) (M n))
    (leak : ∀ n, M n → Λ n)
    {Adv : Type}
    (adv : Adv → ∀ n, (scheme (prf n)).IND_CPA_Adversary)
    {isPPT : Adv → Prop}
    {isPPTPRF : (∀ n, PRFScheme.PRFAdversary (R n) (M n)) → Prop}
    {q : ℕ → ℕ} {p : Polynomial ℕ}
    (hq : ∀ n, q n ≤ p.eval n)
    (hAdvQ : ∀ A, isPPT A → ∀ n, (adv A n).MakesAtMostQueries (q n))
    (hred : ∀ A, isPPT A → ∀ b : Bool,
      isPPTPRF (fun n => prfReduction (prf n) (leak n) (adv A n) b))
    (hCard : negligible fun n => (Fintype.card (R n) : ℝ≥0∞)⁻¹)
    (hPRFSec : (⟨fun B n => (prf n).prfAdvantage (B n)⟩ :
      SecurityGame (∀ n, PRFScheme.PRFAdversary (R n) (M n))).secureAgainst isPPTPRF) :
    (⟨fun A n => (scheme (prf n)).IND_CPA_Advantage ProbCompRuntime.probComp (leak n) (adv A n)⟩ :
      SecurityGame Adv).secureAgainst isPPT := by
  intro A hA
  have hloss : negligible fun n => ((q n * (q n - 1) : ℕ) : ℝ≥0∞) / Fintype.card (R n) := by
    have hpoly : ∀ n, q n * (q n - 1) ≤ (p * p).eval n := fun n => by
      simp only [Polynomial.eval_mul]
      exact Nat.mul_le_mul (hq n) ((Nat.sub_le _ _).trans (hq n))
    simpa only [div_eq_mul_inv] using negligible_natMul_of_poly_bound hCard hpoly
  refine negligible_of_le
    (fun n => IND_CPA_Advantage_le (prf n) (leak n) (adv A n) (hAdvQ A hA n))
    (negligible_add (negligible_add (hPRFSec _ (hred A hA true)) (hPRFSec _ (hred A hA false)))
      hloss)

end PRFEncryption

/-! ## `MerkleDamgard` certificates -/

namespace MerkleDamgard

/-- `inputsRev` preserves block-list length, so `collisionFinder` scans at most `msg.length + 1`
pairs (linear pass). -/
theorem length_inputsRev {C B : Type} (h : C × B → C) (iv : C) :
    ∀ bs : List B, (inputsRev h iv bs).length = bs.length
  | [] => rfl
  | _ :: bs => by simp [inputsRev, length_inputsRev h iv bs]

/-- The zipped reverse input scan in `collisionFinder` checks at most
`min (msg.length + 1) (msg'.length + 1)` pairs. -/
theorem length_zip_inputsRev_pad {C B : Type} (h : C × B → C) (iv : C)
    (encodeLen : ℕ → B) (msg msg' : List B) :
    ((inputsRev h iv (pad encodeLen msg).reverse).zip
      (inputsRev h iv (pad encodeLen msg').reverse)).length =
      min (msg.length + 1) (msg'.length + 1) := by
  simp [length_inputsRev, pad]

/-- Unkeyed CR `secureAgainst` transfer for `MerkleDamgard.hash` under length-block injectivity
`hEnc` on adversary outputs (e.g. `|m| < 2 ^ w` for fixed-width length blocks). -/
theorem cr_secureAgainst
    {C B : ℕ → Type} [∀ n, DecidableEq (C n)] [∀ n, DecidableEq (B n)]
    (h : ∀ n, C n × B n → C n) (iv : ∀ n, C n) (encodeLen : ∀ n, ℕ → B n)
    {Adv : Type}
    (adv : Adv → ∀ n, CollisionResistance.CRAdversary (List (B n)))
    {isPPT : Adv → Prop}
    {isPPT' : (∀ n, CollisionResistance.CRAdversary (C n × B n)) → Prop}
    (hEnc : ∀ A, isPPT A → ∀ n, ∀ msgs ∈ support (m := ProbComp) (adv A n),
      encodeLen n msgs.1.length = encodeLen n msgs.2.length → msgs.1.length = msgs.2.length)
    (hred : ∀ A, isPPT A → isPPT' (fun n => crReduction (h n) (iv n) (encodeLen n) (adv A n)))
    (hSec : (⟨fun B' n => CollisionResistance.crAdvantage (h n) (B' n)⟩ :
      SecurityGame (∀ n, CollisionResistance.CRAdversary (C n × B n))).secureAgainst isPPT') :
    (⟨fun A n => CollisionResistance.crAdvantage (hash (h n) (iv n) (encodeLen n)) (adv A n)⟩ :
      SecurityGame Adv).secureAgainst isPPT := fun A hA =>
  negligible_of_le
    (fun n => crAdvantage_le_crAdvantage_crReduction (h n) (iv n) (encodeLen n) (adv A n)
      (hEnc A hA n))
    (hSec _ (hred A hA))

/-- Keyed CR `secureAgainst` transfer for `MerkleDamgard.keyedHashFamily` under `hEnc`. -/
theorem keyedCR_secureAgainst
    {K C B : ℕ → Type} [∀ n, DecidableEq (C n)] [∀ n, DecidableEq (B n)]
    (H : ∀ n, CollisionResistance.KeyedHashFamily (K n) (C n × B n) (C n))
    (iv : ∀ n, C n) (encodeLen : ∀ n, ℕ → B n)
    {Adv : Type}
    (adv : Adv → ∀ n, CollisionResistance.KeyedCRAdversary (K n) (List (B n)))
    {isPPT : Adv → Prop}
    {isPPT' : (∀ n, CollisionResistance.KeyedCRAdversary (K n) (C n × B n)) → Prop}
    (hEnc : ∀ A, isPPT A → ∀ n k, ∀ msgs ∈ support (adv A n k),
      encodeLen n msgs.1.length = encodeLen n msgs.2.length → msgs.1.length = msgs.2.length)
    (hred : ∀ A, isPPT A →
      isPPT' (fun n => keyedCRReduction (H n) (iv n) (encodeLen n) (adv A n)))
    (hSec : (⟨fun B' n => CollisionResistance.keyedCRAdvantage (H n) (B' n)⟩ :
      SecurityGame (∀ n, CollisionResistance.KeyedCRAdversary (K n) (C n × B n))).secureAgainst
        isPPT') :
    (⟨fun A n => CollisionResistance.keyedCRAdvantage
        (keyedHashFamily (H n) (iv n) (encodeLen n)) (adv A n)⟩ :
      SecurityGame Adv).secureAgainst isPPT := fun A hA =>
  negligible_of_le
    (fun n => keyedCRAdvantage_le_keyedCRAdvantage_keyedCRReduction (H n) (iv n) (encodeLen n)
      (adv A n) (hEnc A hA n))
    (hSec _ (hred A hA))

end MerkleDamgard

/-! ## Continuation-free replay for `AsymmEncAlg.IND_CPA_stepAdversary` -/

namespace AsymmEncAlg

/-- Recorded randomness and challenge replies for continuation-free replay of an IND-CPA prefix.
-/
structure ReplayTrace (C : Type) where
  /-- Recorded answers to `unifSpec` draws, in execution order. -/
  coins : List (Σ t : unifSpec.Domain, unifSpec.Range t)
  /-- Recorded ciphertexts returned to challenge queries `0, …, k - 1`, in execution order. -/
  answers : List C

/-- Continuation-free replay state machine: re-runs `oa` from the start using `trace.coins` for
recorded uniform draws and `trace.answers` for the first `k` challenge queries, injects `cStar` at
challenge query `k`, and switches to the live `IND_CPA_queryImpl pk false` oracle afterwards.
No `C → OracleComp _ α` closure is stored. -/
@[expose] def IND_CPA_replayFrom {M PK SK C : Type}
    (encAlg' : AsymmEncAlg ProbComp M PK SK C) (pk : PK) (cStar : C) {α : Type} :
    OracleComp encAlg'.IND_CPA_oracleSpec α →
      List (Σ t : unifSpec.Domain, unifSpec.Range t) → List C → ProbComp α
  | oa, coins, answers =>
      match oa with
      | .pure a => pure a
      | .liftBind (.inl t) next =>
          match coins with
          | ⟨t', u⟩ :: rest =>
              if h : t' = t then
                IND_CPA_replayFrom encAlg' pk cStar (next (h ▸ u)) rest answers
              else
                (liftM (unifSpec.query t) : ProbComp (unifSpec.Range t)) >>= fun u' =>
                  IND_CPA_replayFrom encAlg' pk cStar (next u') [] []
          | [] =>
              (liftM (unifSpec.query t) : ProbComp (unifSpec.Range t)) >>= fun u' =>
                IND_CPA_replayFrom encAlg' pk cStar (next u') [] []
      | .liftBind (.inr _mm) next =>
          match answers with
          | c :: rest =>
              IND_CPA_replayFrom encAlg' pk cStar (next c) coins rest
          | [] =>
              simulateQ (encAlg'.IND_CPA_queryImpl pk false) (next cStar)

/-- Exact coin-and-answer replay equivalence: if `coins` and `answers` match the first `k`
challenge queries and all uniform draws before challenge query `k`, replaying from the beginning
without storing any continuation produces the exact same post-challenge computation as running
`next cStar` against `IND_CPA_queryImpl pk false`. -/
theorem IND_CPA_replayFrom_pure {M PK SK C α : Type}
    (encAlg' : AsymmEncAlg ProbComp M PK SK C) (pk : PK) (cStar : C) (a : α) :
    IND_CPA_replayFrom encAlg' pk cStar (pure a) [] [] = pure a := rfl

theorem IND_CPA_replayFrom_hit_challenge {M PK SK C α : Type}
    (encAlg' : AsymmEncAlg ProbComp M PK SK C) (pk : PK) (cStar : C) (mm : M × M)
    (next : C → OracleComp encAlg'.IND_CPA_oracleSpec α) :
    IND_CPA_replayFrom encAlg' pk cStar
        (PFunctor.FreeM.liftBind (Sum.inr mm) next) [] [] =
      simulateQ (encAlg'.IND_CPA_queryImpl pk false) (next cStar) := rfl

theorem IND_CPA_replayFrom_coin_step {M PK SK C α : Type}
    (encAlg' : AsymmEncAlg ProbComp M PK SK C) (pk : PK) (cStar : C) (t : unifSpec.Domain)
    (u : unifSpec.Range t) (rest : List (Σ t' : unifSpec.Domain, unifSpec.Range t'))
    (answers : List C)
    (next : unifSpec.Range t → OracleComp encAlg'.IND_CPA_oracleSpec α) :
    IND_CPA_replayFrom encAlg' pk cStar
        (PFunctor.FreeM.liftBind (Sum.inl t) next) (⟨t, u⟩ :: rest) answers =
      IND_CPA_replayFrom encAlg' pk cStar (next u) rest answers := by
  simp [IND_CPA_replayFrom]

theorem IND_CPA_replayFrom_answer_step {M PK SK C α : Type}
    (encAlg' : AsymmEncAlg ProbComp M PK SK C) (pk : PK) (cStar : C) (mm : M × M)
    (c : C) (coins : List (Σ t' : unifSpec.Domain, unifSpec.Range t'))
    (rest : List C)
    (next : C → OracleComp encAlg'.IND_CPA_oracleSpec α) :
    IND_CPA_replayFrom encAlg' pk cStar
        (PFunctor.FreeM.liftBind (Sum.inr mm) next) coins (c :: rest) =
      IND_CPA_replayFrom encAlg' pk cStar (next c) coins rest := by
  simp [IND_CPA_replayFrom]

/-- Relation certifying that a recorded `(coins, answers)` trace agrees with the first `k`
challenge queries of `oa` and ends at the paused continuation `cont`. -/
inductive ReplaysTo {M PK SK C α : Type} (encAlg' : AsymmEncAlg ProbComp M PK SK C) :
    OracleComp encAlg'.IND_CPA_oracleSpec α →
    List (Σ t : unifSpec.Domain, unifSpec.Range t) → List C →
    (C → OracleComp encAlg'.IND_CPA_oracleSpec α) → Prop
  | hit (mm : M × M) (next : C → OracleComp encAlg'.IND_CPA_oracleSpec α) :
      ReplaysTo encAlg' (.liftBind (.inr mm) next) [] [] next
  | coin (t : unifSpec.Domain) (u : unifSpec.Range t)
      (coins : List (Σ t' : unifSpec.Domain, unifSpec.Range t')) (answers : List C)
      (next : unifSpec.Range t → OracleComp encAlg'.IND_CPA_oracleSpec α)
      (cont : C → OracleComp encAlg'.IND_CPA_oracleSpec α)
      (h : ReplaysTo encAlg' (next u) coins answers cont) :
      ReplaysTo encAlg' (.liftBind (.inl t) next) (⟨t, u⟩ :: coins) answers cont
  | answer (mm : M × M) (c : C)
      (coins : List (Σ t' : unifSpec.Domain, unifSpec.Range t')) (answers : List C)
      (next : C → OracleComp encAlg'.IND_CPA_oracleSpec α)
      (cont : C → OracleComp encAlg'.IND_CPA_oracleSpec α)
      (h : ReplaysTo encAlg' (next c) coins answers cont) :
      ReplaysTo encAlg' (.liftBind (.inr mm) next) coins (c :: answers) cont

/-- Whenever `(coins, answers)` records the path of `oa` up to the paused continuation `cont`,
continuation-free replay `IND_CPA_replayFrom` reproduces `simulateQ (IND_CPA_queryImpl pk false)
(cont cStar)` identically for every challenge ciphertext `cStar`. -/
theorem IND_CPA_replayFrom_eq_of_replaysTo {M PK SK C α : Type}
    (encAlg' : AsymmEncAlg ProbComp M PK SK C) (pk : PK) (cStar : C)
    {oa : OracleComp encAlg'.IND_CPA_oracleSpec α}
    {coins : List (Σ t : unifSpec.Domain, unifSpec.Range t)} {answers : List C}
    {cont : C → OracleComp encAlg'.IND_CPA_oracleSpec α}
    (h : ReplaysTo encAlg' oa coins answers cont) :
    IND_CPA_replayFrom encAlg' pk cStar oa coins answers =
      simulateQ (encAlg'.IND_CPA_queryImpl pk false) (cont cStar) := by
  induction h with
  | hit _ _ => rfl
  | coin _ _ _ _ _ _ _ ih =>
      rw [IND_CPA_replayFrom_coin_step, ih]
  | answer _ _ _ _ _ _ _ ih =>
      rw [IND_CPA_replayFrom_answer_step, ih]

end AsymmEncAlg
