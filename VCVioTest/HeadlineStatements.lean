/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

import Examples.OneTimePad.Basic
import Examples.ElGamal.Basic
import VCVio.Schemes.HashAndMac
public import VCVio.Schemes.Schnorr.Signature
import VCVio.CryptoFoundations.MerkleTree.Inductive.Extractability
import VCVio.CryptoFoundations.Fischlin.KnowledgeSoundness.Induction
import VCVio.Quantum.Oracle.Compressed.Equivalence

/-!
# Security statements for classical reductions and compressed execution

The statements below fix the hypotheses, named reductions and numerical conclusions
independently of the proof modules.
-/

namespace oneTimePad

open OracleSpec OracleComp ENNReal

recall evalDist_perfectSecrecyCipherGivenMsgExperiment (sp : ℕ) (msg : BitVec sp) :
    𝒟[(oneTimePad sp).perfectSecrecyCipherGivenMsgExperiment msg] =
      (ProbabilityTheory.uniformOn Set.univ : MeasureTheory.Measure (BitVec sp))

end oneTimePad

namespace elGamalAsymmEnc

open OracleSpec OracleComp ENNReal

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [SampleableType F]
variable {G : Type} [AddCommGroup G] [Module F G] [SampleableType G]
variable {gen : G}

recall elGamal_oneTime_advantage_eq_two_mul_ddhAdvantage
    (hg : Function.Bijective (· • gen : F → G))
    (adv : AsymmEncAlg.IND_CPA_OneTime_Adversary (elGamalAsymmEnc F G gen)) :
    AsymmEncAlg.IND_CPA_OneTime_Advantage (elGamalAsymmEnc F G gen) ProbCompRuntime.probComp adv =
      2 * DiffieHellman.ddhAdvantage gen
        (IND_CPA_OneTime_DDHReduction (F := F) (G := G) (gen := gen) adv)

end elGamalAsymmEnc

namespace HashAndMac

open OracleSpec OracleComp ENNReal CollisionResistance

variable {D K T Kh M : Type}

recall strongUnforgeableAdvantage_le [DecidableEq M] [DecidableEq D] [DecidableEq T]
    (mac : MacAlg ProbComp D K T) (H : KeyedHashFamily Kh M D)
    (adversary : (scheme mac H).UnforgeableAdversary) :
    MacAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp adversary ≤
      MacAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp
          (macReduction mac H adversary) +
        keyedCRAdvantage H (crReduction mac H adversary)

end HashAndMac

namespace Schnorr

open OracleComp OracleSpec DiffieHellman
open scoped ENNReal

variable (F : Type) [Field F] [SampleableType F]
variable (G : Type) [AddCommGroup G] [Module F G] [DecidableEq G]
variable [DecidableEq F] [SampleableType G]

recall signature_euf_cma [Fintype F] (g : G)
    (hg : Function.Bijective (· • g : F → G))
    (M : Type) [DecidableEq M]
    (adv : SignatureAlg.UnforgeableAdversary (signature F G g M))
    (qS qH : ℕ)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound (M := M) (Commit := G) (Chal := F)
      (S' := G × F) (oa := adv.main pk) qS qH) :
    let eps :=
      SignatureAlg.unforgeableAdvantage (FiatShamir.runtime (Commit := G) (Chal := F) M) adv -
      ((qS : ENNReal) * (qS + qH) * ((Fintype.card F : ℝ≥0∞)⁻¹))
    eps * (eps / (qH + 1 : ENNReal) - FiatShamir.challengeSpaceInv F) ≤
      Pr{let x ← dlogExperiment g (dlogReduction F G g M adv qH)}[x = true]

end Schnorr

namespace InductiveMerkleTree

open List OracleSpec OracleComp BinaryTree

variable {α : Type}

recall extractability_rom_bound_coarse [DecidableEq α] [Fintype α]
    [UniformAnswerMeasure (spec α)]
    {s : Skeleton} (𝒜 : Adversary α s) (qb : ℕ)
    (h : 𝒜.IsTwoPhaseTotalQueryBound qb) :
    Pr{let z ← extractabilityExperiment 𝒜}[OpeningExtractionFailure z] ≤
      ((max ((2 * s.leafCount - 1) * qb) (qb.choose 2) +
        (2 * s.leafCount - 1) * s.depth : ℕ) : ENNReal) *
        (Fintype.card α : ENNReal)⁻¹

end InductiveMerkleTree

namespace Fischlin

open OracleComp OracleSpec ENNReal

variable {Stmt Wit Commit PrvState Chal Resp : Type} {rel : Stmt → Wit → Bool}
variable (σ : SigmaProtocol ProbComp Stmt Wit Commit PrvState Chal Resp rel)
  (hr : GenerableRelation Stmt Wit rel)
  (ρ b S : ℕ) (M : Type)
variable [DecidableEq Stmt] [DecidableEq Commit] [DecidableEq Chal] [DecidableEq Resp]
  [FinEnum Chal] [Inhabited Chal] [Inhabited Resp] [DecidableEq M]

recall knowledgeSoundness
    (hss : σ.SpeciallySound) (hur : σ.UniqueResponses)
    (adv : KnowledgeSoundnessAdversary ρ b M)
    (Q : ℕ) (hρ : 0 < ρ)
    (hQ : ∀ x msg, ROQueryBound ρ b M (adv.run x msg) Q)
    (x : Stmt) (msg : M) :
    𝒟[knowledgeSoundnessExperiment σ hr ρ b S M adv.run x msg] {true}
      ≤ knowledgeSoundnessError Q ρ b S

end Fischlin

namespace Quantum

universe u v w

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
  {L : LocalSig.{u, v}} {W : QReg → Type w} {A : QReg}

recall outcomeLaw_compressedRuntime [MeasurableSpace (Σ u, W u)] (I : L.Interp)
    (x : QuantumComp L (qromSpec X Y) W A) (ρ : SubState A) :
    (compressedRuntime X Y).evalDist I x ρ = qromEvalDist I x ρ

end Quantum

/-! ## One adaptive forger at both ends of the reduction -/

public section

namespace Schnorr.RunningExample

open OracleSpec OracleComp DiffieHellman
open scoped ENNReal

variable {F G M : Type} [Field F] [SampleableType F] [AddCommGroup G] [Module F G]
  [DecidableEq G] [DecidableEq F] [SampleableType G]
  (g : G) (m₀ m : M) (r₀ r : G) (z : F) (f : F → M)

/-- Depending on the first challenge, request a signature or hash the candidate forgery. -/
def forger : SignatureAlg.UnforgeableAdversary (signature F G g M) where
  main _ := do
    let c : F ← (FiatShamir.cmaOracleSpec M G F F).query (.inl (.inr (m₀, r₀)))
    if c = 0 then
      let _ ← (FiatShamir.cmaOracleSpec M G F F).query (.inr (f c))
      pure (m, r, z)
    else
      let _ ← (FiatShamir.cmaOracleSpec M G F F).query (.inl (.inr (m, r)))
      pure (m, r, z)

theorem budget (pk : G) :
    FiatShamir.signHashQueryBound M ((forger g m₀ m r₀ r z f).main pk) 1 2 := by
  simp only [FiatShamir.signHashQueryBound, forger, isQueryBoundP_query_bind_iff,
    Bool.false_eq_true, not_false_eq_true, not_true_eq_false, ↓reduceIte, true_and,
    true_or, false_or, Nat.zero_lt_succ]
  constructor <;> intro c <;> split <;> simp [isQueryBoundP_map_iff]

variable [DecidableEq M]

-- The managed simulator starts with an empty cache and spends at most two live hash queries.
example (pk : G) :
    FiatShamir.nmaHashQueryBound M
      ((FiatShamir.simulatedNmaAdv (Schnorr.sigma F G g) (dlogGenerable F g) M
        (simTranscript F G g) (forger g m₀ m r₀ r z f)).main pk) 2 :=
  FiatShamir.simulatedNmaAdv_hashQueryBound (Schnorr.sigma F G g) (dlogGenerable F g) M
    (simTranscript F G g) (forger g m₀ m r₀ r z f) 1 2 (budget g m₀ m r₀ r z f) pk

example [Fintype F] (hg : Function.Bijective (· • g : F → G)) :
    let adv := forger g m₀ m r₀ r z f
    let eps := SignatureAlg.unforgeableAdvantage (FiatShamir.runtime M) adv -
      3 * ((Fintype.card F : ℝ≥0∞)⁻¹)
    eps * (eps / 3 - FiatShamir.challengeSpaceInv F) ≤
      Pr{let x ← dlogExperiment g (dlogReduction F G g M adv 2)}[x = true] := by
  have h := signature_euf_cma F G g hg M (forger g m₀ m r₀ r z f) 1 2
    (budget g m₀ m r₀ r z f)
  norm_num at h ⊢
  exact h

end Schnorr.RunningExample
