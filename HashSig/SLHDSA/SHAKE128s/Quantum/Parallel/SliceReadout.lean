/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.SliceRun
public import VCVio.Quantum.Oracle.Compressed.BatchReadout
import all VCVio.Quantum.Oracle.Compressed.TotalTable

/-!
# Fixed-table execution of a stopped signing history

The oracle table remains the same across batches, signing measurements and
alias exits. The incoming table register may be correlated with the workspace.
-/

public section
open Quantum IPFunctor Matrix
open scoped ENNReal ComplexOrder Kronecker
namespace SLHDSA.SHAKE128s.CanonicalOverlay.Wire
open QuantumRuntime QuantumComp ForsCoverage AdditiveOracle.Parallel

variable {B : ℕ} {D : Finset Bytes} {A : QReg}
    (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ D) (setup : Setup)
    (tape : Bytes → HashOutput) (memo : Bytes → Digest) (key : Digest)
local notation "Table" => (D → DigestBits)
local notation "Addr" => QuantumGame.Address B
local notation "pack" => (compressTotalTable D DigestBits)

/-- The direct oracle on a fixed raw table with one framed randomizer key. -/
@[expose] noncomputable def fixedAnswer (H : Table) (x : Addr) : DigestBits :=
  bitsEquiv (full setup (framedPatch tape key setup.publicSeed (rawBase D H)) x.bytes)

private theorem direct_row (k : ℕ) (E : QReg) (H : Table)
    (π : Matrix (((Fin k → Addr × DigestBits) × E) × Table)
      (((Fin k → Addr × DigestBits) × E) × Table) ℂ) :
    (MatrixMap.conj (evalRow H)).amplifyLeft _
        (routed (baseAddress inside) (framedStockOverlay D (baseAddress inside)
          tape key setup []) k E (purifiedRuntime D DigestBits).batch π) =
      (((parallelOracleQuery (fixedAnswer setup tape key H (B := B)) k).frame E).frame Unit
        ).branch () ((MatrixMap.conj (evalRow H)).amplifyLeft _ π) := by
  rw [evalRow_routed]
  have eq : (fun x : Addr => (framedStockOverlay D (baseAddress inside)
      tape key setup [] x).getD (H (baseAddress inside x))) = fixedAnswer setup tape key H := by
    funext x
    exact bitsEquiv.symm_apply_eq.mp
      (framedStockOverlay_getD D (baseAddress inside) tape key setup [] H x)
  rw [eq]

/-- A Boolean event on a fixed table and the public output history. -/
abbrev RowEvent (D : Finset Bytes) :=
  (D → DigestBits) → Game.Forgery → List HashOutput → Game.SigningLog → Bool

variable (accept : RowEvent D) (H : D → DigestBits)

/-- Signing instrument at one fixed raw table. -/
@[expose] noncomputable def fixedSign (m : Message) (E : QReg) (e : A ≃ Unit × E)
    (h : List HashOutput) : SubInstrument (A × Unit) ((Unit × E) × Unit) SigningResult :=
  (additiveOracleRuntime H).run₂ .instruments
    (coveragePort (A := A) D inside setup memo (.inr m) E e h)

/-- Parallel calls use the patched table. Signing reads the same underlying
table through the memo port, stopping before a nonce alias. -/
@[expose] noncomputable def fixedSlice (p : Program B A) :
    List HashOutput → Game.SigningLog → Matrix (A × Unit) (A × Unit) ℂ → ℝ≥0∞ :=
  IFreeM.fold (P := QuantumComp.toIPFunctor operations (ports B))
    (D := fun U => List HashOutput → Game.SigningLog →
      Matrix (U × Unit) (U × Unit) ℂ → ℝ≥0∞)
    (fun _ y h log ρ => if submittedNonce y = some key then ENNReal.ofReal ρ.trace.re
      else if accept H y h log then ENNReal.ofReal ρ.trace.re else 0)
    (fun U cmd next => match cmd with
      | .prim o => fun h log ρ =>
          let op := (LocalSig.Interp.instruments o.val).frame Unit
          ∑' z, next (.up z) h log (op.branch z ρ)
      | .query (.inl k) E e => fun h log ρ =>
          let input := ((SubInstrument.relabel e).frame Unit).branch () ρ
          let op :=
            ((parallelOracleQuery (fixedAnswer setup tape key H (B := B)) k).frame E).frame Unit
          next (.up ()) h log (op.branch () input)
      | .query (.inr m) E e => fun h log ρ =>
          if m.frame.map memo = some key then ENNReal.ofReal ρ.trace.re
          else
            ∑' z : SigningResult, next (.up z.2) (referenceLedger Addr (.inr m) z h)
              (log ++ [⟨m, z.2⟩]) ((fixedSign inside setup memo H (A := U) m E e h).branch z ρ)) p

private theorem local_row {U R S : Type} [Fintype U] [Fintype R] [Fintype S]
    {ι : Type} {W : ι → Type} [∀ i, Fintype (W i)] (op : DSubInstrument U ι W) (z : ι)
    (M : MatrixMap R S) (π : Matrix (U × R) (U × R) ℂ) :
    (op.frame S).branch z (M.amplifyLeft U π) =
      M.amplifyLeft (W z) ((op.frame R).branch z π) :=
  LinearMap.congr_fun (DSubInstrument.Intertwines.frame_amplifyLeft op M z) π

private theorem frame_row {U W R S : Type} [Fintype U] [Fintype W] [Fintype R] [Fintype S]
    {ι : Type} (op : SubInstrument U W ι) (z : ι) (M : MatrixMap R S)
    (π : Matrix (U × R) (U × R) ℂ) :
    (op.frame S).branch z (M.amplifyLeft U π) =
      M.amplifyLeft W ((op.frame R).branch z π) :=
  LinearMap.congr_fun (DSubInstrument.Intertwines.frame_amplifyLeft op M z) π

/-- Reading a compressed terminal test on a purified state measures the
accepted diagonal blocks. The table register can be entangled with the output. -/
@[expose] def ReadsRows (test : Terminal D) (event : RowEvent D) : Prop :=
  ∀ (U : QReg) y c h log (π : Matrix (U × Table) (U × Table) ℂ), π.PosSemidef →
    test U y c h log ((pack).amplifyLeft U π) =
      ∑' F : Table, if event F y h log then
        ENNReal.ofReal ((MatrixMap.conj (evalRow F)).amplifyLeft U π).trace.re else 0

/-- A fixed table suffices for all direct batches and signing branches,
including the full incoming trace used by either alias exit. -/
theorem sliceRun_rows (test : Terminal D) (read : ReadsRows test accept)
    (p : Program B A) (h : List HashOutput) (log : Game.SigningLog)
    {π : Matrix (A × Table) (A × Table) ℂ} (hp : π.PosSemidef) :
    sliceRun inside setup tape memo key test p h log ((pack).amplifyLeft A π) =
      ∑' F : Table, fixedSlice inside setup tape memo key accept F p h log
        ((MatrixMap.conj (evalRow F)).amplifyLeft A π) := by
  induction p using QuantumComp.inductionOn generalizing h log with
  | pure A y =>
    change (if submittedNonce y = some key then ENNReal.ofReal ((pack).amplifyLeft A π).trace.re
        else test A y (NonceCache.ofMemo memo) h log ((pack).amplifyLeft A π)) =
      ∑' F : Table, if submittedNonce y = some key then
          ENNReal.ofReal ((MatrixMap.conj (evalRow F)).amplifyLeft A π).trace.re
        else if accept F y h log then
          ENNReal.ofReal ((MatrixMap.conj (evalRow F)).amplifyLeft A π).trace.re else 0
    split_ifs with stop
    · exact trace_mass_rows (A := A) hp
    · exact read A y _ h log π hp
  | primBind A o next ih =>
    let op := LocalSig.Interp.instruments o.val
    change (∑' z, sliceRun inside setup tape memo key test (next z) h log
      ((op.frame _).branch z ((pack).amplifyLeft A π))) =
        ∑' F : Table, ∑' z, fixedSlice inside setup tape memo key accept F (next z) h log
          ((op.frame Unit).branch z ((MatrixMap.conj (evalRow F)).amplifyLeft A π))
    rw [tsum_comm (f := fun F z => fixedSlice inside setup tape memo key accept F
      (next z) h log ((op.frame Unit).branch z ((MatrixMap.conj (evalRow F)).amplifyLeft A π)))]
    refine tsum_congr fun z => ?_
    erw [local_row op z pack π, ih z h log ((op.frame Table).posSemidef_branch_apply z hp)]
    exact tsum_congr fun F => congrArg _ (local_row op z _ π).symm
  | queryBind A i E e next ih =>
    cases i with
    | inl k =>
      let op := SubInstrument.relabel e
      let input := (op.frame Table).branch () π
      let addr := baseAddress inside
      let over := framedStockOverlay D addr tape key setup []
      have pos := (op.frame Table).posSemidef_branch_apply () hp
      change sliceRun inside setup tape memo key test (next ()) h log
        (MatrixMap.conj (routedKraus addr over k E)
          ((op.frame _).branch () ((pack).amplifyLeft A π))) = _
      erw [frame_row op () pack π, compress_routed addr over k E input]
      refine (ih () h log (posSemidef_routed addr over k E pos)).trans ?_
      refine tsum_congr fun F => ?_
      erw [direct_row inside setup tape key k E F input, ← frame_row op () _ π]
      rfl
    | inr m =>
      let call := coveragePort (A := A) D inside setup memo (.inr m) E e h
      let op := (purifiedRuntime D DigestBits).run₂ .instruments call
      let after := fun z : SigningResult => referenceLedger Addr (.inr m) z h
      change (if m.frame.map memo = some key then ENNReal.ofReal ((pack).amplifyLeft A π).trace.re
        else ∑' z : SigningResult, sliceRun inside setup tape memo key test (next z.2)
          (after z) (log ++ [⟨m, z.2⟩]) (((compressedRuntime D DigestBits).run₂
            .instruments call).branch z ((pack).amplifyLeft A π))) =
        ∑' F : Table, if m.frame.map memo = some key then
          ENNReal.ofReal ((MatrixMap.conj (evalRow F)).amplifyLeft A π).trace.re
        else ∑' z : SigningResult, fixedSlice inside setup tape memo key accept F
          (next z.2) (after z) (log ++ [⟨m, z.2⟩]) ((fixedSign inside setup memo F m E e h).branch z
            ((MatrixMap.conj (evalRow F)).amplifyLeft A π))
      by_cases stop : m.frame.map memo = some key
      · simp only [stop, ↓reduceIte]
        exact trace_mass_rows (A := A) hp
      simp only [stop, ↓reduceIte]
      conv_rhs => rw [tsum_comm]
      refine tsum_congr fun z => ?_
      have eq := LinearMap.congr_fun (QuantumRuntime.simulation₂
        (R₁ := purifiedRuntime D DigestBits) (R₂ := compressedRuntime D DigestBits)
        (V := pack) .instruments intertwines_compressTotalTable_step call z) π
      erw [eq]
      refine (ih z.2 (after z) (log ++ [⟨m, z.2⟩])
        (op.posSemidef_branch_apply z hp)).trans ?_
      exact tsum_congr fun F => congrArg _ (evalRow_branch F call z π)

end SLHDSA.SHAKE128s.CanonicalOverlay.Wire
