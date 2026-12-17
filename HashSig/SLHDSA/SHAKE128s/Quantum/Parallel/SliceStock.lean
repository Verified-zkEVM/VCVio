/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.SliceEvent
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.Transport
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Tables.Overlay

/-!
# The parallel canonical experiment on a shared raw table

The verifier, all signing replies and every coherent gate use the same
canonical table. The terminal decision checks freshness against the entire log.
-/

public section
open Quantum Matrix IPFunctor OracleComp OracleSpec
open scoped ComplexOrder ENNReal
namespace SLHDSA.SHAKE128s.CanonicalOverlay.Wire
open QuantumComp QuantumRuntime ForsCoverage HiddenVerifier

variable {B : ℕ} {A : QReg} (setup : Setup) (base : Bytes → HashOutput)

/-- Deterministic signing result at the shared canonical table. -/
@[expose] noncomputable def stockReply (m : Message) : SigningResult :=
  signingResult (stockMemo setup base) setup (full setup base) m

/-- A coherent gate on the same canonical table used for signing. -/
@[expose] noncomputable def stockGate (B k : ℕ) (E : QReg) :=
  ((parallelOracleQuery (fun x : QuantumGame.Address B =>
    bitsEquiv (full setup base x.bytes)) k).frame E).frame Unit

open Classical in
/-- Fixed-table strong forgery mass for a parallel public program. -/
@[expose] noncomputable def stockRun (p : Program B A) :
    Game.SigningLog → Matrix (A × Unit) (A × Unit) ℂ → ℝ≥0∞ :=
  IFreeM.fold (P := QuantumComp.toIPFunctor operations (ports B))
    (D := fun U => Game.SigningLog → Matrix (U × Unit) (U × Unit) ℂ → ℝ≥0∞)
    (fun _ y log ρ => if Game.Fresh log y ∧
        wireVerifyResult (QueryCache.ofFn (some ∘ full setup base))
          setup.pk y.message y.signature = true then ENNReal.ofReal ρ.trace.re else 0)
    (fun _ cmd next => match cmd with
      | .prim o => fun log ρ =>
          let op := (LocalSig.Interp.instruments o.val).frame Unit
          ∑' z, next (.up z) log (op.branch z ρ)
      | .query (.inl k) E e => fun log ρ =>
          let input := ((SubInstrument.relabel e).frame Unit).branch () ρ
          next (.up ()) log ((stockGate setup base B k E).branch () input)
      | .query (.inr m) _ e => fun log ρ =>
          let reply := (stockReply setup base m).2
          next (.up reply) (log ++ [⟨m, reply⟩])
            (((SubInstrument.relabel e).frame Unit).branch () ρ)) p

/-- A stopped branch can charge the full remaining stock computation to its input trace. -/
theorem stockRun_le_trace (p : Program B A) (log : Game.SigningLog)
    {ρ : Matrix (A × Unit) (A × Unit) ℂ} (hp : ρ.PosSemidef) :
    stockRun setup base p log ρ ≤ ENNReal.ofReal ρ.trace.re := by
  classical
  induction p using QuantumComp.inductionOn generalizing log with
  | pure A y =>
    change (if Game.Fresh log y ∧ wireVerifyResult (QueryCache.ofFn (some ∘ full setup base))
      setup.pk y.message y.signature = true then ENNReal.ofReal ρ.trace.re else 0) ≤ _
    split <;> simp
  | primBind A o next ih =>
    let op := (LocalSig.Interp.instruments o.val).frame Unit
    exact (tsum_le_tsum fun z => ih z log (op.posSemidef_branch_apply z hp)).trans
      (op.isCPTNIFamily.tsum_ofReal_trace_re_le hp)
  | queryBind A i E e next ih =>
    let pre := (SubInstrument.relabel e).frame Unit
    have pos := pre.posSemidef_branch_apply () hp
    have tr := ENNReal.ofReal_le_ofReal (pre.trace_re_branch_apply_le () hp)
    cases i with
    | inl k =>
      let op := stockGate setup base B k E
      exact (ih () log (op.posSemidef_branch_apply () pos)).trans
        ((ENNReal.ofReal_le_ofReal (op.trace_re_branch_apply_le () pos)).trans tr)
    | inr m =>
      let r := (stockReply setup base m).2
      exact (ih r (log ++ [⟨m, r⟩]) pos).trans tr

variable {D : Finset Bytes} (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ D)

/-- On separated prefixes, the sole live signing branch relabels the
workspace and returns the deterministic digest and reply. -/
theorem fixedSign_live (memo : Bytes → Digest) (F : D → DigestBits)
    (sep : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    (m : Message) (E : QReg) (e : A ≃ Unit × E) (h : List HashOutput)
    (ρ : Matrix (A × Unit) (A × Unit) ℂ) :
    (fixedSign inside setup memo F m E e h).branch
      (signingResult memo setup (rawBase D F) m) ρ =
        ((SubInstrument.relabel e).frame Unit).branch () ρ := by
  unfold fixedSign coveragePort
  erw [QuantumRuntime.run₂_act_bind, run₂_coverageSign D F _ setup sep memo h m,
    signingResult_reference_eq_base setup sep h, DSubInstrument.branch_bind_unit,
    LinearMap.comp_apply, SubInstrument.branch_pure_self]
  rfl

end SLHDSA.SHAKE128s.CanonicalOverlay.Wire
