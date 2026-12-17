/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.SliceRun
public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.SliceBudget
import all HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.TerminalRun

/-!
# Adaptive framed-slice comparison at a fixed tape

The key sum is taken over the entire execution. At a direct call the
patched suffix is held fixed for each key. All subsequent differences
are priced on the same key-independent canonical input.
-/

public section
open Quantum IPFunctor Matrix
open scoped ENNReal ComplexOrder
namespace SLHDSA.SHAKE128s.CanonicalOverlay.Wire
open QuantumRuntime QuantumComp ForsCoverage

variable {B : ℕ} {D : Finset Bytes} {A : QReg}
    (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ D) (setup : Setup)
    (tape : Bytes → HashOutput) (memo : Bytes → Digest) (test : Terminal D)
local notation "DB" => Database D DigestBits
local notation "Addr" => QuantumGame.Address B

/-- A complete nonce cache turns each deferred signing call into the
fixed-memo signing instrument, even for a repeated frame. -/
theorem graphRun_memo_sign (S : Finset Bytes) (memo : Bytes → Digest)
    (m : Message) (E : QReg) (e : A ≃ Unit × E)
    (next : Option Bytes → Program B (QReg.of (Unit × E)))
    (h : List HashOutput) (log : Game.SigningLog) (ρ : Matrix (A × DB) (A × DB) ℂ) :
    graphRun inside setup S .canonical test (queryBind (.inr m) E e next)
        (NonceCache.ofMemo memo) h log ρ =
      ∑' z : SigningResult, graphRun inside setup S .canonical test (next z.2)
        (NonceCache.ofMemo memo) (referenceLedger Addr (.inr m) z h) (log ++ [⟨m, z.2⟩])
        ((((compressedRuntime D DigestBits).run₂ .instruments
          (coveragePort D inside setup memo (.inr m) E e h)).branch z) ρ) := by
  let go := fun c' : NonceCache => ∑' z : SigningResult,
    graphRun inside setup S .canonical test (next z.2) c' (referenceLedger Addr (.inr m) z h)
      (log ++ [⟨m, z.2⟩]) ((((compressedRuntime D DigestBits).run₂ .instruments
        (coveragePort D inside setup c'.installed (.inr m) E e h)).branch z) ρ)
  change withSigningNonce S (NonceCache.ofMemo memo) m.frame go = _
  rw [withSigningNonce_ofMemo]
  unfold go
  rw [NonceCache.installed_ofMemo]

/-- Parallel direct calls, signing aliases and the submitted nonce share
one secret key. The common tape is arbitrary and may determine every signing reply. -/
theorem sliceRun_bound (S : Finset Bytes)
    (valid : ∀ U y c h log, RootComparison (test U y c h log))
    (p : Program B A) {d Q s : ℕ} (depth : p.IsQueryChargeBound rounds d)
    (work : p.IsQueryChargeBound points Q) (sign : p.IsQueryChargeBound requests s)
    (h : List HashOutput) (log : Game.SigningLog)
    {ρ : Matrix (A × DB) (A × DB) ℂ} (hp : ρ.PosSemidef) :
    SliceBound d Q s (fun key => sliceRun inside setup tape memo key test p h log ρ)
      (graphRun inside setup S .canonical test p (NonceCache.ofMemo memo) h log ρ)
      (ENNReal.ofReal ρ.trace.re) := by
  induction p using QuantumComp.inductionOn generalizing d Q s h log with
  | pure A y =>
    exact SliceBound.terminal (submittedNonce y)
  | primBind A o next ih =>
    rw [isQueryChargeBound_primBind_iff] at depth work sign
    let op := (LocalSig.Interp.instruments o.val).frame DB
    have b := SliceBound.branches (fun z => ih z (depth z) (work z) (sign z) h log
      (op.posSemidef_branch_apply z hp)) (op.isCPTNIFamily.tsum_ofReal_trace_re_le hp)
    exact b
  | queryBind A i E e next ih =>
    rw [isQueryChargeBound_queryBind_iff] at depth work sign
    cases i with
    | inl k =>
      let pre := (SubInstrument.relabel e).frame DB
      let input := pre.branch () ρ
      have pos := pre.posSemidef_branch_apply () hp
      have tr := ENNReal.ofReal_le_ofReal (pre.trace_re_branch_apply_le () hp)
      have step (key : Digest) := RootComparison.apply
        (sliceRun_comparison inside setup tape memo key test valid (next ()) h log)
        pos (sliceOp inside setup tape key k E) (fullOp inside setup k E)
      have tail := ih () (depth.2 ()) (work.2 ()) (sign.2 ()) h log
        ((MatrixMap.isCP_conj (fullOp inside setup k E)).posSemidef pos)
      have cost := (sum_sliceError_le inside setup tape k E pos).trans (mul_le_mul_right tr _)
      have post := (ENNReal.ofReal_le_ofReal (full_tni inside setup k E input pos)).trans tr
      exact SliceBound.direct (d := d) (Q := Q) (s := s) (k := k) depth.1 work.1
        step cost tail post
    | inr m =>
      erw [graphRun_memo_sign inside setup test S memo m E e next h log ρ]
      let op := (compressedRuntime D DigestBits).run₂ .instruments
        (coveragePort D inside setup memo (.inr m) E e h)
      have b := SliceBound.branches (fun z : SigningResult =>
        ih z.2 (depth.2 z.2) (work.2 z.2) (sign.2 z.2) (referenceLedger Addr (.inr m) z h)
          (log ++ [⟨m, z.2⟩]) (op.posSemidef_branch_apply z hp))
        (op.isCPTNIFamily.tsum_ofReal_trace_re_le hp)
      exact SliceBound.sign (s := s) (m.frame.map memo) sign.1 b

end SLHDSA.SHAKE128s.CanonicalOverlay.Wire
