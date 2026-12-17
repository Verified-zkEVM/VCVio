/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.SerialCompiler
public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.SliceStock
import VCVio.Quantum.Oracle.DeterministicCalls
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.Adversary

/-!
# Singleton batches on a fixed canonical table

A basis read yields the wire bytes with certainty. A coherent query
transports bytewise XOR through the one-lane encoding on every input matrix.
-/

public section
open Quantum Matrix OracleComp OracleSpec
open scoped ENNReal ComplexOrder
namespace SLHDSA.SHAKE128s.CanonicalOverlay.Wire.Serial
open QuantumComp ForsCoverage HiddenVerifier

variable {B : ℕ} {A C E : QReg} (setup : Setup) (base : Bytes → HashOutput)
local notation "Mat" X => Matrix (X × Unit) (X × Unit) ℂ

/-- The surviving mass scales linearly with a nonnegative input weight. -/
theorem stockRun_smul (p : Program B A) (log : Game.SigningLog)
    (ρ : Mat A) (r : ℝ) (hr : 0 ≤ r) :
    stockRun setup base p log ((r : ℂ) • ρ) =
      ENNReal.ofReal r * stockRun setup base p log ρ := by
  classical
  induction p using QuantumComp.inductionOn generalizing log with
  | pure A y =>
    have eq (σ : Mat A) : stockRun (B := B) (A := A) setup base (QuantumComp.pure y) log σ =
        if Game.Fresh log y ∧ wireVerifyResult (QueryCache.ofFn (some ∘ full setup base))
          setup.pk y.message y.signature = true then ENNReal.ofReal σ.trace.re else 0 := rfl
    rw [eq, eq, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, ENNReal.ofReal_mul hr]
    split <;> simp
  | primBind A o next ih =>
    let op := (LocalSig.Interp.instruments o.val).frame Unit
    have eq (σ : Mat A) : stockRun setup base (primBind o next) log σ =
        ∑' z, stockRun setup base (next z) log (op.branch z σ) := rfl
    rw [eq, eq, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun z => by rw [map_smul, ih]
  | queryBind A i E e next ih =>
    let pre := (SubInstrument.relabel e).frame Unit
    cases i with
    | inl k =>
      let op := stockGate setup base B k E
      have eq (σ : Mat A) : stockRun setup base (QuantumComp.queryBind (.inl k) E e next) log σ =
          stockRun setup base (next ()) log (op.branch () (pre.branch () σ)) := rfl
      erw [eq, eq, map_smul, map_smul, ih]
      rfl
    | inr m =>
      let r := (stockReply setup base m).2
      have eq (σ : Mat A) : stockRun setup base (QuantumComp.queryBind (.inr m) E e next) log σ =
          stockRun setup base (next r) (log ++ [⟨m, r⟩]) (pre.branch () σ) := rfl
      erw [eq, eq, map_smul, ih]
      rfl

/-- The continuation receives the unnormalized branch of the local instrument. -/
theorem stockRun_step {α : Type} [Finite α] (op : SubInstrument A C α)
    (next : α → Program B C) (log : Game.SigningLog) (ρ : Mat A) :
    stockRun setup base (step op next) log ρ =
      ∑' a, stockRun setup base (next a) log ((op.frame Unit).branch a ρ) := rfl

/-- Signing appends the request and reply even when the signer rejects. -/
theorem stockRun_sign (m : Message) (next : Option Bytes → Program B A)
    (log : Game.SigningLog) (ρ : Mat A) :
    stockRun setup base (sign m next) log ρ =
      let r := (stockReply setup base m).2
      stockRun setup base (next r) (log ++ [⟨m, r⟩]) ρ := by
  let e := Equiv.uniqueProd A Unit
  let r := (stockReply setup base m).2
  change (∑' u : Unit, stockRun setup base (next r) (log ++ [⟨m, r⟩])
    (((SubInstrument.relabel e).frame Unit).branch u
      (((SubInstrument.relabel e.symm).frame Unit).branch () ρ))) = _
  rw [tsum_fintype, Fintype.sum_unique, SubInstrument.frame_relabel, SubInstrument.frame_relabel,
    SubInstrument.relabel_branch_apply, SubInstrument.relabel_branch_apply]
  congr 1

/-- A measured singleton batch always returns the table value at its input. -/
theorem stockRun_read (a : QuantumGame.Address B) (next : FIPS205.Answer → Program B A)
    (log : Game.SigningLog) (ρ : Mat A) :
    stockRun setup base (read a next) log ρ =
      stockRun setup base (next (Bridge.answerEquiv (full setup base a.bytes))) log ρ := by
  let : DecidableEq ((Fin 1 → QuantumGame.Address B × DigestBits) × A) :=
    @instDecidableEqProd _ _ ((ports B).In (.inl 1)).decEq A.decEq
  let f := fun x : QuantumGame.Address B => bitsEquiv (full setup base x.bytes)
  let e := parallelOracleEquiv f 1
  let v := fun _ : Fin 1 => (a, (0 : DigestBits))
  let g := fun (out : Fin 1 → QuantumGame.Address B × DigestBits) (_ : Unit) =>
    answerBits.symm (out 0).2
  let prep := (QComp.callBasisPrep.{0,0,0} (spec := ports B) (.inl 1) A v).frame Unit
  let meas := (QComp.callBasisMeasure (spec := ports B) (.inl 1) A g ()).frame Unit
  let gate := stockGate setup base B 1 A
  have h := QComp.framed_callBasis_relabel (spec := ports B) (.inl 1) A (QReg.of Unit) v e () g
  have val : g (e v) () = Bridge.answerEquiv (full setup base a.bytes) := by
    change answerBits.symm (0 + bitsEquiv (full setup base a.bytes)) = _
    simp [answerBits]
  erw [val] at h
  have eq (z : FIPS205.Answer) :
      meas.branch z (gate.branch () (prep.branch () ρ)) =
        (SubInstrument.pure (Bridge.answerEquiv (full setup base a.bytes))).branch z ρ := by
    have hz := congrArg (fun op : SubInstrument (A × Unit) (A × Unit) FIPS205.Answer =>
      op.branch z ρ) h
    simp only [DSubInstrument.branch_bind_unit, LinearMap.comp_apply] at hz
    unfold gate stockGate parallelOracleQuery
    rw [SubInstrument.frame_relabel, SubInstrument.frame_relabel]
    exact hz
  rw [read, stockRun_step, tsum_fintype, Fintype.sum_unique]
  change (∑' z, stockRun setup base (next z) log (meas.branch z
    (gate.branch () (((SubInstrument.relabel (Equiv.refl _)).frame Unit).branch ()
      (prep.branch () ρ))))) = _
  erw [SubInstrument.relabel_refl, SubInstrument.frame_pure, SubInstrument.branch_pure_self]
  change (∑' z, stockRun setup base (next z) log (meas.branch z
    (gate.branch () (prep.branch () ρ)))) = _
  rw [tsum_eq_single (Bridge.answerEquiv (full setup base a.bytes))]
  · rw [eq, SubInstrument.branch_pure_self]
    rfl
  · intro z hz
    rw [eq, SubInstrument.branch_pure_of_ne hz, LinearMap.zero_apply]
    simpa using stockRun_le_trace setup base (next z) log (Matrix.PosSemidef.zero)

private theorem conjugate {X Y : Type}
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (e : X ≃ Y) (p : Equiv.Perm Y) (g : Equiv.Perm X)
    (h : ∀ x, e (g x) = p (e x)) (ρ : Mat X) :
    ((SubInstrument.relabel e.symm).frame Unit).branch ()
      (((SubInstrument.relabel p).frame Unit).branch ()
        (((SubInstrument.relabel e).frame Unit).branch () ρ)) =
      ((SubInstrument.relabel g).frame Unit).branch () ρ := by
  have inv (x : X) : e.symm (p.symm (e x)) = g.symm x := by
    rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq, ← h, Equiv.apply_symm_apply]
  simp only [SubInstrument.frame_relabel, SubInstrument.relabel_branch_apply]
  ext ⟨i, u⟩ ⟨j, w⟩
  simp [inv]

/-- The singleton coherent gate agrees with bytewise XOR for all initial states,
including those entangled with the spectator register. -/
theorem stockRun_hash (E : QReg) (p : QuantumGame.Program B E)
    (log : Game.SigningLog) (ρ : Mat(QuantumGame.Workspace B E)) :
    stockRun setup base (compile E (.hash p)) log ρ =
      stockRun setup base (compile E p) log
        ((((SubInstrument.relabel (QuantumGame.queryPerm (Bridge.answerEquiv ∘
          full setup base ∘ QuantumGame.Address.bytes))).frame E).frame Unit).branch () ρ) := by
  let : DecidableEq ((Fin 1 → QuantumGame.Address B × DigestBits) × E) :=
    @instDecidableEqProd _ _ ((ports B).In (.inl 1)).decEq E.decEq
  let f := full setup base ∘ QuantumGame.Address.bytes (B := B)
  let e := lane B E
  let g := QuantumGame.queryPerm (Bridge.answerEquiv ∘ f)
  let u := parallelOracleEquiv (bitsEquiv ∘ f) 1
  have h (x : QuantumGame.Workspace B E) :
      e ((g.prodCongr (Equiv.refl E)) x) = (u.prodCongr (Equiv.refl E)) (e x) := by
    refine Prod.ext (funext fun i => ?_) rfl
    exact congrArg Prod.fst (exposeWire_queryPerm (E := E) f x)
  rw [compile]
  change (∑' z : Unit, stockRun setup base (compile E p) log
    (((SubInstrument.relabel e.symm).frame Unit).branch z
      ((((SubInstrument.relabel u).frame E).frame Unit).branch ()
        (((SubInstrument.relabel e).frame Unit).branch () ρ)))) = _
  rw [tsum_fintype, Fintype.sum_unique, SubInstrument.frame_relabel u,
    SubInstrument.frame_relabel g]
  exact congrArg (stockRun setup base (compile E p) log) (conjugate _ _ _ h ρ)

end SLHDSA.SHAKE128s.CanonicalOverlay.Wire.Serial
