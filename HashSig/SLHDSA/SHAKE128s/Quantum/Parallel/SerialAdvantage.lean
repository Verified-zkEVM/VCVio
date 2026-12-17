/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.SerialRun
public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.ProgramForgery
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Tables.Overlay

/-!
# The serial QROM game as a width-one parallel game

The serial and parallel experiments choose their finite table domains differently.
On their union the same uniform table supplies key generation and every subsequent
read. Restriction to the parallel domain preserves the resulting advantage.
-/

public section
open Quantum OracleComp OracleSpec MeasureTheory
open scoped ENNReal
namespace SLHDSA.SHAKE128s.CanonicalOverlay.Wire
open SLHDSA.SHAKE128s.CanonicalGraph RandomizerGate
variable {B : ℕ} {E : QReg}
    (a : QuantumGame.Adversary B E (PublicKeyCore FIPS205.core))

/-- Run the serial adversary on the FIPS encoding of the parallel public key. -/
@[expose] noncomputable def serialProgram (pk : PublicKey) :
    Program B (QReg.of (QuantumGame.Workspace B E)) :=
  Serial.compile E (a.main (Bridge.pkMap pk))

local notation "extend" => OracleComp.extendTable (R := fun _ : Bytes => HashOutput)
local notation "Keys" => SecretKeyCore FIPS205.core × PublicKeyCore FIPS205.core

private theorem common_table (T : Finset Bytes) (hc : canonicalDomain ⊆ T)
    (ha : QuantumGame.analysisDomain FIPS205.scheme a ⊆ T) :
    QuantumGame.advantage a = publicForgery (serialProgram a) a.initial T := by
  classical
  let next := fun z : (T → HashOutput) × Keys =>
    wireRun z.2 (extend T z.1) (serialProgram a (publicDigests z.2.2)) []
      (a.initial.prod (SubState.basis ())).matrix
  have law := (canonicalTable_keygen_eq_stock T hc).map next
  let : MeasurableSpace ℝ≥0∞ := ⊤
  have eq := congrArg (fun μ : Measure ℝ≥0∞ => ∫⁻ y, y ∂μ) law.evalDist_eq
  simp only [lintegral_evalDist_eq_tsum] at eq
  simp_rw [tsum_prEvent_map_mul, tsum_prEvent_bind_mul, tsum_prEvent_pure_mul] at eq
  simp only [publicForgery, expectMass_def]
  refine Eq.trans ?_ eq
  rw [advantage_eq_mean_fullWireWinMass_of_subset a T hc ha]
  simp only [lintegral_evalDist_eq_tsum]
  apply tsum_congr
  intro seeds
  apply congrArg (_ * ·)
  apply tsum_congr
  intro p
  apply congrArg (_ * ·)
  let setup : Setup := ⟨seeds.1, seeds.2, p.2⟩
  have extend_full := extendTable_full T setup p.1
    (fun node => hc (canonicalInput_mem_canonicalDomain _ _ node))
  simp only [next, canonicalKeys, publicDigests_pkMap]
  rw [extend_full]
  exact (Serial.stockRun_compile setup (extend T p.1) a).symm.trans
    (wireRun_full setup (extend T p.1) (serialProgram a setup.pk) [] _).symm

/-- The public parallel game realizes every serial adversary with exactly the same
strong-forgery probability. The equality requires no resource caps. -/
theorem advantage_eq_publicForgery :
    QuantumGame.advantage a = publicForgery (serialProgram a) a.initial
      (closeRandomizerDomain (jointDomain (serialProgram a))) := by
  let D := closeRandomizerDomain (jointDomain (serialProgram a))
  let T := D ∪ QuantumGame.analysisDomain FIPS205.scheme a
  have sub : ∀ pk, domain pk (serialProgram a pk) ⊆ D := domain_subset_joint _
  have fits (pk : PublicKey) : domain pk (serialProgram a pk) ⊆ T :=
    (sub pk).trans Finset.subset_union_left
  rw [common_table a T ((canonical_subset_domain _ _).trans (fits ⟨0, 0⟩))
    Finset.subset_union_right, publicForgery_eq_canonical _ _ _ fits,
    publicForgery_eq_canonical _ _ _ sub]

/-- Each serial direct call costs one round and one evaluation. Every signing attempt
counts once, including a rejected request. No batch has more than one lane. -/
theorem serialProgram_caps {q s : ℕ} (h : ∀ pk, (a.main pk).Within q s) (pk : PublicKey) :
    (serialProgram a pk).IsQueryChargeBound (widthExcess 1) 0 ∧
    (serialProgram a pk).IsQueryChargeBound rounds q ∧
    (serialProgram a pk).IsQueryChargeBound points q ∧
    (serialProgram a pk).IsQueryChargeBound requests s := by
  have cost := fun c t hc => Serial.cost c t hc E _ (h (Bridge.pkMap pk))
  unfold serialProgram
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [widthExcess, points] using cost (widthExcess 1) 0 (fun _ => rfl)
  · simpa [rounds] using cost rounds 0 (fun _ => rfl)
  · simpa [points] using cost points 0 (fun _ => rfl)
  · simpa [requests] using cost requests 1 (fun _ => rfl)

end SLHDSA.SHAKE128s.CanonicalOverlay.Wire
