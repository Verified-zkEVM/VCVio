/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.Calls
public import VCVio.Quantum.Oracle.Compressed.Equivalence
import VCVio.Quantum.Oracle.Overlay
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.Calls
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Tables.Overlay
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.Terminal
import all HashSig.SLHDSA.SHAKE128s.Quantum.Structural.ForgeryEvents
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.OpenExperiment
import VCVio.Quantum.Oracle.DeterministicCalls

/-!
# Executing the open wire adversary on one base-table oracle

The compiler carries the signing ledger as classical continuation data. Direct
ports act coherently on the exposed address and answer. Signing ports read the
memoized address and return the same digest draw and signature as the reference.
-/

public section

open Quantum OracleComp IPFunctor
namespace SLHDSA.SHAKE128s.CanonicalOverlay
open ForsCoverage QuantumComp

/-- Move the spectator of a direct call beside the address. -/
@[expose] def swapResponse (X Y E : Type) : (X × Y) × E ≃ (X × E) × Y where
  toFun p := ((p.1.1, p.2), p.1.2)
  invFun p := ((p.1.1, p.2), p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

variable {B : ℕ} (D : Finset Bytes) (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ D)
  (setup : Setup) (memo : Bytes → Digest)

/-- Compile one source port with its exposed register and arbitrary spectator. -/
noncomputable def coveragePort {A : QReg} (i : (referenceSpec (QuantumGame.Address B)).Port)
    (E : QReg) (e : A ≃ (referenceSpec (QuantumGame.Address B)).In i × E)
    (served : List HashOutput) :
    QComp (qromSpec D DigestBits) A (QReg.of ((referenceSpec (QuantumGame.Address B)).Out i × E))
      ((referenceSpec (QuantumGame.Address B)).Result i) :=
  match i with
  | .inl () =>
    let swap := swapResponse (QuantumGame.Address B) DigestBits E
    (QComp.act (B := QReg.of ((QuantumGame.Address B × E) × DigestBits))
      (SubInstrument.relabel (e.trans swap))).bind fun _ =>
      (AdditiveOracle.overlayCall
        (fun p : QuantumGame.Address B × E => (⟨p.1.bytes, inside p.1⟩ : D))
        (fun p => (openAt setup served p.1.bytes).map bitsEquiv)).bind fun _ =>
          QComp.act (SubInstrument.relabel swap.symm)
  | .inr request =>
    (QComp.act (B := QReg.of (Unit × E)) (SubInstrument.relabel e)).bind fun _ =>
      coverageSign D (QReg.of (Unit × E)) setup memo request

/-- At a fixed base table on a publicly separated setup, each compiled port is the call of the
reference runtime on the decoded table: direct ports read the open overlay over the table, and
signing ports return the reference signing result. -/
theorem run₂_coveragePort (H : D → DigestBits)
    (separated : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    {A : QReg} (i : (referenceSpec (QuantumGame.Address B)).Port) (E : QReg)
    (e : A ≃ (referenceSpec (QuantumGame.Address B)).In i × E) (served : List HashOutput) :
    (additiveOracleRuntime H).run₂ .instruments (coveragePort D inside setup memo i E e served) =
      (referenceRuntime QuantumGame.Address.bytes (rawBase D H) memo setup served).queryStep
        i E e := by
  let runtime := referenceRuntime (X := QuantumGame.Address B) QuantumGame.Address.bytes
    (rawBase D H) memo setup served
  cases i with
  | inl u =>
    cases u
    let addr := fun x : QuantumGame.Address B =>
      bitsEquiv (reference setup served (rawBase D H) x.bytes)
    have step : runtime.step (.inl ()) =
        (SubInstrument.relabel ((oracleEquiv addr).prodCongr (Equiv.refl Unit))).bind
          (fun _ => SubInstrument.pure ()) := by
      change (oracleQuery addr).frame Unit = _
      rw [AdditiveOracle.oracleQuery_eq_relabel, SubInstrument.frame_relabel,
        SubInstrument.bind_pure]
    change _ = runtime.queryStep (.inl ()) E e
    rw [runtime.queryStep_eq_relabel_bind_pure (.inl ()) E e _ () step]
    erw [SubInstrument.bind_pure]
    unfold coveragePort
    erw [AdditiveOracle.run₂_relabel_overlayCall, SubInstrument.frame_relabel]
    congr 1
    apply Equiv.ext
    rintro ⟨a, u⟩
    have lookup (x : QuantumGame.Address B) :
        ((openAt setup served x.bytes).map bitsEquiv).getD (H ⟨x.bytes, inside x⟩) = addr x := by
      cases ho : openAt setup served x.bytes <;>
        simp [addr, reference, ho, rawBase, extendTable, inside x]
    exact congrArg (fun y => ((((e a).1.1, (e a).1.2 + y), (e a).2), u)) (lookup (e a).1.1)
  | inr request =>
    let reply := signingResult memo setup (reference setup served (rawBase D H)) request
    have step : runtime.step (.inr request) =
        (SubInstrument.relabel (Equiv.refl (Unit × Unit))).bind
          (fun _ => SubInstrument.pure reply) := by
      rw [SubInstrument.relabel_refl, SubInstrument.pure_bind]
      rfl
    change _ = runtime.queryStep (.inr request) E e
    rw [runtime.queryStep_eq_relabel_bind_pure (.inr request) E e _ reply step]
    unfold coveragePort
    erw [QuantumRuntime.run₂_act_bind, run₂_coverageSign D H _ setup separated,
      SubInstrument.frame_relabel]
    rfl

/-- Compile a reference program with a classical disclosure ledger. The finishing
continuation can use the final register, ledger, and the program's return value. -/
noncomputable def compileCoverage {S : QReg → Type} {A W : QReg} {α : Type}
    (finish : ∀ U, S U → List HashOutput → QComp (qromSpec D DigestBits) U W α)
    (x : QuantumComp LocalSig.instruments (referenceSpec (QuantumGame.Address B)) S A) :
    List HashOutput → QComp (qromSpec D DigestBits) A W α :=
  IFreeM.fold (P := QuantumComp.toIPFunctor LocalSig.instruments
      (referenceSpec (QuantumGame.Address B)))
    (D := fun U => List HashOutput → QComp (qromSpec D DigestBits) U W α)
    finish (fun _ cmd next => match cmd with
      | .prim o => fun h => QuantumComp₂.primBind o (fun b => next (ULift.up b) h)
      | .query i E e => fun h => (coveragePort D inside setup memo i E e h).bind
          fun r => next (ULift.up r) (referenceLedger _ i r h)) x

/-- In any base-table runtime, the compiled instrument is the history interpreter
whose direct and signing steps execute the corresponding base calls. This description
retains the runtime's private register throughout the program. -/
theorem run₂_compileCoverage_withHistory (R : QuantumRuntime (qromSpec D DigestBits))
    {S : QReg → Type} {A W : QReg} {α : Type}
    (finish : ∀ U, S U → List HashOutput → QComp (qromSpec D DigestBits) U W α)
    (x : QuantumComp LocalSig.instruments (referenceSpec (QuantumGame.Address B)) S A)
    (served : List HashOutput) :
    R.run₂ .instruments
        (compileCoverage D inside setup memo finish x served) =
      (runWithHistory R.D (fun _ _ h => h) (referenceLedger (QuantumGame.Address B))
        (fun o _ => (LocalSig.Interp.instruments o).frame R.D)
        (fun i E e h => R.run₂ .instruments (coveragePort D inside setup memo i E e h)) x
        served).bind
        (fun b => R.run₂ .instruments (finish b.2.1 b.2.2 b.1)) := by
  induction x using QuantumComp.inductionOn generalizing served with
  | pure A y =>
    rw [runWithHistory_pure_eq]
    erw [DSubInstrument.ret_bind]
    rfl
  | primBind A o k ih =>
    change R.run₂ .instruments (QuantumComp₂.primBind o
      (fun b => compileCoverage D inside setup memo finish (k b) served)) = _
    erw [QuantumRuntime.run₂_primBind]
    rw [runWithHistory_primBind]
    refine Eq.trans ?_ (DSubInstrument.bind_assoc _ _ _).symm
    exact congrArg (DSubInstrument.bind ((LocalSig.Interp.instruments o).frame R.D))
      (funext fun b => ih b served)
  | queryBind A i E e k ih =>
    change R.run₂ .instruments ((coveragePort D inside setup memo i E e
      served).bind (fun r => compileCoverage D inside setup memo finish (k r)
        (referenceLedger _ i r served))) = _
    erw [QuantumRuntime.run₂_bind]
    rw [runWithHistory_queryBind]
    refine Eq.trans ?_ (DSubInstrument.bind_assoc _ _ _).symm
    exact congrArg (DSubInstrument.bind
      (R.run₂ .instruments (coveragePort D inside setup memo i E e served)))
      (funext fun r => ih r (referenceLedger _ i r served))

/-- At each fixed table the compiler preserves the entire reference instrument
followed by the chosen continuation. The equality applies to trace-losing branches. -/
theorem run₂_compileCoverage (H : D → DigestBits)
    (separated : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    {S : QReg → Type} {A W : QReg} {α : Type}
    (finish : ∀ U, S U → List HashOutput → QComp (qromSpec D DigestBits) U W α)
    (x : QuantumComp LocalSig.instruments (referenceSpec (QuantumGame.Address B)) S A)
    (served : List HashOutput) :
    (additiveOracleRuntime H).run₂ .instruments
        (compileCoverage D inside setup memo finish x served) =
      (referenceTerminal QuantumGame.Address.bytes (rawBase D H) memo .instruments setup x
        served).bind
        (fun b => (additiveOracleRuntime H).run₂ .instruments (finish b.2.1 b.2.2 b.1)) := by
  rw [run₂_compileCoverage_withHistory]
  simp_rw [run₂_coveragePort D inside setup memo H separated]
  rfl

open QuantumGame MeasureTheory
open scoped ENNReal

private noncomputable def finishCoverage {W : QReg} (U : QReg)
    (y : QuantumComp₂.Leaf W (Game.Forgery × Game.SigningLog) U) (h : List HashOutput) :
    QComp (qromSpec D DigestBits) U W Bool := by
  obtain ⟨hw, forge, log⟩ := y
  subst U
  exact terminalCoverageCall D W setup memo h forge log

/-- Run the stock wire adversary and read its fresh covered-digest event at termination
using a single base-table oracle shared across all three kinds of call. -/
noncomputable def wireCoverageProgram {E : QReg}
    (a : Adversary B E (PublicKeyCore FIPS205.core)) :=
  compileCoverage D inside setup memo (finishCoverage D setup memo)
    (wireProgram (a.main (Bridge.pkMap setup.pk)) []) []

/-- At fixed base and memo tables the true branch of the compiled wire program
has exactly the reference experiment's fresh covered-digest mass. -/
theorem wireCoverageProgram_fixed (H : D → DigestBits)
    (separated : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    {E : QReg} (a : Adversary B E (PublicKeyCore FIPS205.core)) :
    (additiveOracleRuntime H).evalDist₂ .instruments
        (wireCoverageProgram D inside setup memo a) a.initial {true} =
      openWireFreshCoveredDigestMass a setup (rawBase D H) memo := by
  classical
  let : MeasurableSpace (List HashOutput × WireLeaf B E) := ⊤
  rw [QuantumRuntime.evalDist₂, wireCoverageProgram]
  erw [run₂_compileCoverage D inside setup memo H separated]
  rw [openWireFreshCoveredDigestMass, openWireMass]
  erw [DSubInstrument.outcomeMeasure_bind,
    Measure.sum_apply _ (measurableSet_singleton true),
    DSubInstrument.outcomeMeasure_apply _ _ MeasurableSet.of_discrete]
  apply tsum_congr
  rintro ⟨ledger, U, ⟨rfl, forge, log⟩⟩
  rw [finishCoverage, run₂_terminalCoverageCall]
  erw [DSubInstrument.outcomeMeasure_apply_singleton]
  by_cases hit : FreshCoveredDigest setup (rawBase D H) memo ledger forge log
  · simp [hit, wireOutput, QuantumComp₂.leafEquiv]
    rfl
  · simp only [hit, decide_false,
      SubInstrument.branch_pure_of_ne (by decide : true ≠ false), wireOutput,
      QuantumComp₂.leafEquiv, Equiv.coe_fn_symm_mk, Set.indicator_apply, Set.mem_ofPred_eq,
      ite_false, mul_zero, ENNReal.ofReal_eq_zero]
    change (0 : Matrix (Workspace B E × Unit) (Workspace B E × Unit) ℂ).trace.re ≤ 0
    simp

/-- On every separated setup, the compressed wire program's success probability is
the uniform average of the stock fresh covered-digest masses on the same domain. -/
theorem wireCoverageProgram_compressed
    (separated : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    {E : QReg} (a : Adversary B E (PublicKeyCore FIPS205.core)) :
    (compressedRuntime D DigestBits).evalDist₂ .instruments
        (wireCoverageProgram D inside setup memo a) a.initial {true} =
      ((Fintype.card DigestBits : ℝ≥0∞) ^ Fintype.card D)⁻¹ *
        ∑ H : D → DigestBits, openWireFreshCoveredDigestMass a setup (rawBase D H) memo := by
  rw [outcomeLaw₂_compressedRuntime, qromEvalDist₂_eq_sum, smul_apply, smul_eq_mul, sum_apply]
  simp only [wireCoverageProgram_fixed D inside setup memo _ separated]

end SLHDSA.SHAKE128s.CanonicalOverlay
