/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.SliceStock
public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.SliceMean
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Tables.Overlay
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.Memo

/-!
# From canonical byte forgeries to the joint compressed effect

The key used by signing may differ from the unused PRF coordinate in
the independent reference setup. A live branch keeps the exact log
and workspace. Alias exits pay the trace before any further operation.
-/

public section
open Quantum Matrix OracleComp OracleSpec
open scoped ComplexOrder ENNReal
namespace SLHDSA.SHAKE128s.CanonicalOverlay.Wire
open QuantumComp QuantumRuntime ForsCoverage HiddenVerifier

variable {B : ℕ} {A : QReg} {D S : Finset Bytes}
    (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ D) (setup : Setup)
    (tape : Bytes → HashOutput) (key : Digest) (t : S → HashOutput) (F : D → DigestBits)
local notation "actual" => (Setup.mk key setup.publicSeed setup.table)
local notation "patch" => framedPatch tape key setup.publicSeed (rawBase D F)
local notation "memo" => signingTapeMemo S t
/-- The signing instrument sums over all encoded signatures and the failure outcome. -/
noncomputable local instance : Fintype (Option Signature) := Fintype.ofFinite _

private theorem reply_eq (m : Message)
    (sep : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    (different : some setup.publicSeed ≠ some key)
    (entry : ∀ f, m.frame = some f → ∃ hf : f ∈ S, tape f = t ⟨f, hf⟩)
    (live : m.frame.map memo ≠ some key) :
    stockReply actual patch m = signingResult memo setup (rawBase D F) m := by
  unfold stockReply
  rw [signingResult_eq_of_slice_live actual tape (rawBase D F) t m entry different live]
  have draw : drawSigningDigest (full actual (rawBase D F)) setup.pk memo m =
      drawSigningDigest (rawBase D F) setup.pk memo m := by
    unfold drawSigningDigest
    cases m.frame with
    | none => rfl
    | some f =>
      simp only [Option.map_some, full]
      erw [Setup.warm_messageInput actual sep (memo f) f]
      rfl
  unfold signingResult
  change (drawSigningDigest (full actual (rawBase D F)) setup.pk memo m,
    assembleSignature actual (drawSigningDigest (full actual (rawBase D F)) setup.pk memo m)) = _
  rw [draw]
  cases drawSigningDigest (rawBase D F) setup.pk memo m with
  | none => rfl
  | some z =>
    unfold assembleSignature
    simp only [Option.map_some]
    rw [cellSig_congr setup.publicSeed key setup.prf setup.table setup.table
      (fun _ => Finset.univ) (fun _ _ => rfl) z.1 z.2 (fun _ => Finset.mem_univ _)]

private theorem reply_bytes (m : Message) :
    ∃ sig : Option Signature, sig.map Signature.toBytes = (stockReply actual patch m).2 := by
  unfold stockReply signingResult assembleSignature
  cases drawSigningDigest (full actual patch) (actual).pk (stockMemo actual patch) m with
  | none => exact ⟨none, rfl⟩
  | some z => exact ⟨some (cellSig (actual).warm (actual).sk z.1 z.2), rfl⟩

/-- Every live prefix of the canonical run is dominated by the stopped
experiment with the joint terminal event. All required logging invariants
are propagated through the actual adaptive program. -/
theorem stockRun_le_fixedSlice
    (sep : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    (different : some setup.publicSeed ≠ some key)
    (entry : ∀ f (hf : f ∈ S), tape f = t ⟨f, hf⟩)
    (p : Program B A) (cover : frames p ⊆ S)
    (h : List HashOutput) (log : Game.SigningLog)
    (tracks : SigningLogTracks setup (rawBase D F) memo log h)
    {ρ : Matrix (A × Unit) (A × Unit) ℂ} (hp : ρ.PosSemidef) :
    stockRun actual patch p log ρ ≤
      fixedSlice inside setup tape memo key (jointEvent setup D) F p h log ρ := by
  classical
  induction p using QuantumComp.inductionOn generalizing h log with
  | pure A y =>
    change (if Game.Fresh log y ∧ wireVerifyResult (QueryCache.ofFn (some ∘ full actual patch))
        (actual).pk y.message y.signature = true then ENNReal.ofReal ρ.trace.re else 0) ≤
      if submittedNonce y = some key then ENNReal.ofReal ρ.trace.re
      else if jointEvent setup D F y h log then ENNReal.ofReal ρ.trace.re else 0
    split
    · rename_i win
      split
      · exact le_rfl
      · rename_i live
        rw [jointEvent_of_accept setup key tape F y tracks different live win.1 win.2]
        simp
    · exact zero_le
  | primBind A o next ih =>
    let op := (LocalSig.Interp.instruments o.val).frame Unit
    exact tsum_le_tsum fun z => ih z ((frames_prim o next z).trans cover) h log tracks
      (op.posSemidef_branch_apply z hp)
  | queryBind A i E e next ih =>
    let pre := (SubInstrument.relabel e).frame Unit
    have pos := pre.posSemidef_branch_apply () hp
    cases i with
    | inl k =>
      exact ih () cover h log tracks ((stockGate actual patch B k E).posSemidef_branch_apply () pos)
    | inr m =>
      let z := signingResult memo setup (rawBase D F) m
      let op := fixedSign inside setup memo F m E e h
      let r := (stockReply actual patch m).2
      change stockRun actual patch (next r) (log ++ [⟨m, r⟩]) (pre.branch () ρ) ≤
        if m.frame.map memo = some key then ENNReal.ofReal ρ.trace.re
        else ∑' b : SigningResult, fixedSlice inside setup tape memo key (jointEvent setup D)
          F (next b.2) (serveSigningDigest h b.1) (log ++ [⟨m, b.2⟩]) (op.branch b ρ)
      split
      · exact (stockRun_le_trace actual patch _ _ pos).trans
          (ENNReal.ofReal_le_ofReal (pre.trace_re_branch_apply_le () hp))
      rename_i live
      erw [frames_sign m E e next] at cover
      have same : r = z.2 := congrArg Prod.snd (reply_eq setup tape key t F m sep different
        (fun f hf => by
          have mem : f ∈ S := cover (Finset.mem_union_left _ (by simp [hf]))
          exact ⟨mem, entry f mem⟩) live)
      have tail : frames (next z.2) ⊆ S := by
        obtain ⟨sig, eq⟩ := reply_bytes setup tape key F m
        intro f hf
        apply cover
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨sig, Finset.mem_univ _, ?_⟩)
        rwa [show sig.map Signature.toBytes = z.2 from eq.trans same]
      refine le_trans ?_ (le_tsum _ z)
      have state : op.branch z ρ = pre.branch () ρ :=
        fixedSign_live setup inside memo F sep m E e h ρ
      erw [same, state]
      exact ih z.2 tail _ _ (tracks.sign m) pos

end SLHDSA.SHAKE128s.CanonicalOverlay.Wire
