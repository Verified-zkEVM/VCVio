/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.SigningKraus
public import HashSig.SLHDSA.SHAKE128s.Quantum.Memo.JointProjectedAverage
public import HashSig.SLHDSA.SHAKE128s.Quantum.Memo.FramedStock
import VCVio.Quantum.Oracle.DeterministicCalls

/-!
# Compiled stock ports over one base-table oracle

A stock runtime answers a direct call from an overlay of the base oracle and a signing call with
the reference's signing read. `stockPort over` compiles each port of the reference signature to a
program over the random oracle on a finite domain `D`:

* a direct port exposes the address and response of the call, with the spectator beside the
  address, and makes one overlaid call (`AdditiveOracle.overlayCall`) whose overlay reads the
  address only;
* a signing port is the signing port of the compiled coverage program (`coveragePort`).

Two runs identify the compiled ports.

* Against the compressed oracle, each port is the call of any runtime over the compressed
  database whose direct step is the stock step `stockSteps` of the overlay and whose signing step
  is the signing read (`run₂_stockPort_compressedRuntime`). The direct half rests on
  `AdditiveOracle.overlayCompressedKraus_fst_apply`, the signing half on
  `run₂_coveragePort_inr_compressedRuntime_of_eq`.
* Against one base table `H`, each port is the call of the table runtime that reads the overlay
  over `H` on the direct port and returns the reference signing result over `H`
  (`run₂_stockPort_additiveOracleRuntime`). For the framed stock overlay the direct table is the
  full canonical table of the framed patch (`run₂_stockPort_framedStockOverlay`).
-/

public section

open Quantum Matrix OracleComp
open scoped Kronecker

namespace SLHDSA.SHAKE128s.CanonicalOverlay

open ForsCoverage QuantumComp

variable (D : Finset Bytes) {B : ℕ} (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ D)
  (setup : Setup) (memo : Bytes → Digest)

/-- **The compiled stock port.** A direct port makes one overlaid call whose overlay is `over` at
the current ledger, read at the address; a signing port is the signing port of the compiled
coverage program. -/
noncomputable def stockPort (over : List HashOutput → QuantumGame.Address B → Option DigestBits)
    {A : QReg} (i : (referenceSpec (QuantumGame.Address B)).Port) (E : QReg)
    (e : A ≃ (referenceSpec (QuantumGame.Address B)).In i × E) (served : List HashOutput) :
    QComp (qromSpec D DigestBits) A (QReg.of ((referenceSpec (QuantumGame.Address B)).Out i × E))
      ((referenceSpec (QuantumGame.Address B)).Result i) :=
  match i with
  | .inl () =>
    let swap := swapResponse (QuantumGame.Address B) DigestBits E
    (QComp.act (B := QReg.of ((QuantumGame.Address B × E) × DigestBits))
      (SubInstrument.relabel (e.trans swap))).bind fun _ =>
      (AdditiveOracle.overlayCall
        (fun p : QuantumGame.Address B × E => (⟨p.1.bytes, inside p.1⟩ : D))
        (fun p => over served p.1)).bind fun _ =>
          QComp.act (SubInstrument.relabel swap.symm)
  | .inr request => coveragePort D inside setup memo (.inr request) E e served

/-! ## Against the compressed oracle -/

/-- The direct stock port against the compressed oracle: expose the spectator beside the address,
make the overlaid compressed call, and restore the register order. -/
private theorem run₂_stockPort_inl
    (over : List HashOutput → QuantumGame.Address B → Option DigestBits) (E : QReg) {A : QReg}
    (e : A ≃ (referenceSpec (QuantumGame.Address B)).In (.inl ()) × E) (served : List HashOutput) :
    (compressedRuntime D DigestBits).run₂ .instruments
        (stockPort D inside setup memo over (.inl ()) E e served) =
      ((SubInstrument.relabel
          ((e : A.carrier ≃ (QuantumGame.Address B × DigestBits) × E.carrier).trans
            (swapResponse (QuantumGame.Address B) DigestBits E))).frame
          (Database D DigestBits)).bind
        fun _ => ((compressedRuntime D DigestBits).run₂ .instruments
          (AdditiveOracle.overlayCall
            (fun p : QuantumGame.Address B × E => (⟨p.1.bytes, inside p.1⟩ : D))
            (fun p => over served p.1))).bind fun _ =>
          (SubInstrument.relabel (swapResponse (QuantumGame.Address B) DigestBits E).symm).frame
            (Database D DigestBits) := by
  unfold stockPort
  rw [QuantumRuntime.run₂_act_bind]
  refine congrArg (fun k => DSubInstrument.bind _ k) (funext fun _ => ?_)
  rw [QuantumRuntime.run₂_bind]
  refine congrArg (fun k => DSubInstrument.bind _ k) (funext fun _ => ?_)
  change (compressedRuntime D DigestBits).run₂ .instruments (QComp.act (A := QReg.of
    ((QuantumGame.Address B × E) × DigestBits))
    (B := QReg.of ((QuantumGame.Address B × DigestBits) × E))
    (SubInstrument.relabel (swapResponse (QuantumGame.Address B) DigestBits E).symm)) = _
  rw [QuantumRuntime.run₂_act, SubInstrument.bind_pure]

/-- Entrywise form of the direct stock port: moving the spectator beside the address,
conjugating by the overlaid call that reads only the address, and moving it back is the overlaid
call amplified by the spectator. -/
private theorem relabel_conj_overlay_swapResponse {X Y Z E A : Type} [Fintype X]
    [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y] [Fintype Z] [DecidableEq Z]
    [Fintype E] [DecidableEq E] [Fintype A] [DecidableEq A] (address : X → Z) (over : X → Option Y)
    (e : A ≃ (X × Y) × E) (ρ : Matrix (A × Database Z Y) (A × Database Z Y) ℂ) :
    (SubInstrument.relabel
        ((swapResponse X Y E).symm.prodCongr (Equiv.refl (Database Z Y)))).branch ()
        (MatrixMap.conj (AdditiveOracle.overlayCompressedKraus (fun p : X × E => address p.1)
          (fun p => over p.1))
        ((SubInstrument.relabel ((e.trans (swapResponse X Y E)).prodCongr
          (Equiv.refl (Database Z Y)))).branch () ρ)) =
      (SubInstrument.relabel (QuantumRuntime.queryEquivOut (X × Y) (Database Z Y) E)).branch ()
        ((MatrixMap.conj (AdditiveOracle.overlayCompressedKraus address over)).amplify E
          ((SubInstrument.relabel (QuantumRuntime.queryEquivIn e (Database Z Y))).branch ()
            ρ)) := by
  ext ⟨⟨⟨x, y⟩, ε⟩, d⟩ ⟨⟨⟨x', y'⟩, ε'⟩, d'⟩
  simp only [SubInstrument.relabel_branch_apply, submatrix_apply, MatrixMap.amplify_apply,
    MatrixMap.conj_apply, Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type,
    Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.symm_symm, Equiv.refl_symm,
    Equiv.coe_refl, Prod.map_apply, id_eq, Equiv.symm_trans_apply,
    swapResponse, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, QuantumRuntime.queryEquivOut,
    QuantumRuntime.queryEquivIn, AdditiveOracle.overlayCompressedKraus_fst_apply]
  simp only [ite_mul, zero_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single ε' (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp

/-- **The compiled stock ports over the compressed oracle.** Run on the compressed oracle, each
compiled stock port, with its exposure of the port register and any spectator, is the call of any
runtime over the compressed database whose direct step is the stock step of the overlay and whose
signing step is the reference's signing read. -/
theorem run₂_stockPort_compressedRuntime
    (over : List HashOutput → QuantumGame.Address B → Option DigestBits) {A : QReg}
    (i : (referenceSpec (QuantumGame.Address B)).Port) (E : QReg)
    (e : A ≃ (referenceSpec (QuantumGame.Address B)).In i × E) (served : List HashOutput)
    (init : SubState (QReg.of (Database D DigestBits)))
    (steps : (i : (referenceSpec (QuantumGame.Address B)).Port) →
      SubInstrument ((referenceSpec (QuantumGame.Address B)).In i × Database D DigestBits)
        ((referenceSpec (QuantumGame.Address B)).Out i × Database D DigestBits)
        ((referenceSpec (QuantumGame.Address B)).Result i))
    (direct : ∀ u, steps (.inl u) =
      stockSteps D (fun x => ⟨x.bytes, inside x⟩) setup memo (over served) (.inl u))
    (signing : ∀ request, steps (.inr request) = signStep D setup memo request) :
    (compressedRuntime D DigestBits).run₂ .instruments
        (stockPort D inside setup memo over i E e served) =
      (QuantumRuntime.mk (QReg.of (Database D DigestBits)) init steps).queryStep i E e := by
  cases i with
  | inr request =>
    exact run₂_coveragePort_inr_compressedRuntime_of_eq D inside setup memo request E e served
      init steps (signing request)
  | inl u =>
    cases u
    refine DSubInstrument.ext (funext fun (r : Unit) => LinearMap.ext fun ρ => ?_)
    refine Eq.trans ?_ (QuantumRuntime.queryStep_branch_apply
      (R := QuantumRuntime.mk (QReg.of (Database D DigestBits)) init steps) (.inl ()) E e r ρ).symm
    change _ = (SubInstrument.relabel (QuantumRuntime.queryEquivOut _ (Database D DigestBits)
      E)).branch () (((steps (.inl ())).branch r).amplify E
        ((SubInstrument.relabel (QuantumRuntime.queryEquivIn e (Database D DigestBits))).branch ()
          ρ))
    rw [direct]
    erw [stockSteps_branch]
    rw [run₂_stockPort_inl]
    erw [DSubInstrument.branch_bind_unit, LinearMap.comp_apply, DSubInstrument.branch_bind_unit,
      LinearMap.comp_apply, AdditiveOracle.branch_run₂_overlayCall_compressedRuntime]
    rw [SubInstrument.frame_relabel, SubInstrument.frame_relabel]
    exact relabel_conj_overlay_swapResponse
      (fun x : QuantumGame.Address B => (⟨x.bytes, inside x⟩ : D)) (over served) e ρ

/-! ## Against one base table -/

/-- **The compiled stock ports at one base table.** If the overlay read over the base table `H`
decodes to the table `table` on every direct address, then on a publicly separated setup each
compiled stock port is the call of the table runtime reading `table` on the direct port and
returning the reference signing result over `H`. -/
theorem run₂_stockPort_additiveOracleRuntime
    (over : List HashOutput → QuantumGame.Address B → Option DigestBits) (H : D → DigestBits)
    (table : Bytes → HashOutput) (served : List HashOutput)
    (reads : ∀ x : QuantumGame.Address B,
      bitsEquiv.symm ((over served x).getD (H ⟨x.bytes, inside x⟩)) = table x.bytes)
    (separated : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    {A : QReg} (i : (referenceSpec (QuantumGame.Address B)).Port) (E : QReg)
    (e : A ≃ (referenceSpec (QuantumGame.Address B)).In i × E) :
    (additiveOracleRuntime H).run₂ .instruments
        (stockPort D inside setup memo over i E e served) =
      (tableRuntime QuantumGame.Address.bytes table
        (signingResult memo setup (reference setup served (rawBase D H)))).queryStep i E e := by
  cases i with
  | inr request =>
    change (additiveOracleRuntime H).run₂ .instruments
      (coveragePort D inside setup memo (.inr request) E e served) = _
    rw [run₂_coveragePort D inside setup memo H separated (.inr request) E e served]
    let reply := signingResult memo setup (reference setup served (rawBase D H)) request
    let runtime := tableRuntime (X := QuantumGame.Address B) QuantumGame.Address.bytes table
      (signingResult memo setup (reference setup served (rawBase D H)))
    let runtime' := referenceRuntime (X := QuantumGame.Address B) QuantumGame.Address.bytes
      (rawBase D H) memo setup served
    have step : runtime.step (.inr request) =
        (SubInstrument.relabel (Equiv.refl (Unit × Unit))).bind
          (fun _ => SubInstrument.pure reply) := by
      rw [SubInstrument.relabel_refl, SubInstrument.pure_bind]
      rfl
    have step' : runtime'.step (.inr request) =
        (SubInstrument.relabel (Equiv.refl (Unit × Unit))).bind
          (fun _ => SubInstrument.pure reply) := by
      rw [SubInstrument.relabel_refl, SubInstrument.pure_bind]
      rfl
    change runtime'.queryStep (.inr request) E e = runtime.queryStep (.inr request) E e
    rw [runtime.queryStep_eq_relabel_bind_pure (.inr request) E e _ reply step,
      runtime'.queryStep_eq_relabel_bind_pure (.inr request) E e _ reply step']
  | inl u =>
    cases u
    let runtime := tableRuntime (X := QuantumGame.Address B) QuantumGame.Address.bytes table
      (signingResult memo setup (reference setup served (rawBase D H)))
    let addr := fun x : QuantumGame.Address B => bitsEquiv (table x.bytes)
    have step : runtime.step (.inl ()) =
        (SubInstrument.relabel ((oracleEquiv addr).prodCongr (Equiv.refl Unit))).bind
          (fun _ => SubInstrument.pure ()) := by
      change (oracleQuery addr).frame Unit = _
      rw [AdditiveOracle.oracleQuery_eq_relabel, SubInstrument.frame_relabel,
        SubInstrument.bind_pure]
    change _ = runtime.queryStep (.inl ()) E e
    rw [runtime.queryStep_eq_relabel_bind_pure (.inl ()) E e _ () step]
    erw [SubInstrument.bind_pure]
    unfold stockPort
    erw [AdditiveOracle.run₂_relabel_overlayCall, SubInstrument.frame_relabel]
    congr 1
    apply Equiv.ext
    rintro ⟨a, u⟩
    have lookup (x : QuantumGame.Address B) :
        (over served x).getD (H ⟨x.bytes, inside x⟩) = addr x := by
      change _ = bitsEquiv (table x.bytes)
      rw [← reads x, Equiv.apply_symm_apply]
    exact congrArg (fun y => ((((e a).1.1, (e a).1.2 + y), (e a).2), u)) (lookup (e a).1.1)

/-- **The compiled framed stock ports at one base table.** With the framed stock overlay of a tape
and a key, the direct table of `run₂_stockPort_additiveOracleRuntime` is the full canonical table
of the framed patch of the decoded base table. Signing still reads the reference oracle over the
decoded base table itself; at a request that is not a signing alias of the key, it agrees with
signing over the framed patch (`signingResult_reference_eq_of_signingAlias_eq_false`). -/
theorem run₂_stockPort_framedStockOverlay (tape : Bytes → HashOutput) (key : Digest)
    (H : D → DigestBits) (served : List HashOutput)
    (separated : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    {A : QReg} (i : (referenceSpec (QuantumGame.Address B)).Port) (E : QReg)
    (e : A ≃ (referenceSpec (QuantumGame.Address B)).In i × E) :
    (additiveOracleRuntime H).run₂ .instruments
        (stockPort D inside setup memo
          (framedStockOverlay D (fun x => ⟨x.bytes, inside x⟩) tape key setup) i E e served) =
      (tableRuntime QuantumGame.Address.bytes
        (full setup (framedPatch tape key setup.publicSeed (rawBase D H)))
        (signingResult memo setup (reference setup served (rawBase D H)))).queryStep i E e :=
  run₂_stockPort_additiveOracleRuntime D inside setup memo _ H _ served
    (fun x => framedStockOverlay_getD D (fun x => ⟨x.bytes, inside x⟩) tape key setup served H x)
    separated i E e

end SLHDSA.SHAKE128s.CanonicalOverlay
