/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Serial.Reference
public import HashSig.SLHDSA.SHAKE128s.Quantum.Serial.Witness
import HashSig.SLHDSA.SHAKE128s.Quantum.Memo.MessageCellSupport
import VCVio.Quantum.Oracle.Compressed.DecompressedDiagonal

/-!
# The serial bound: domination of the stock terminal effect

This file proves the stock terminal domination of the serial comparison
(`Serial.StockTerminalDomination`) for every adversary, public seed, padding and suffix tape
(`Serial.stockTerminalDomination`), with the verifier witnesses of `Serial.Witness`.

* `freshCoveredFinish_eq_sum`: the FreshCoveredDigest mass of a leaf is the decompressed weight of
  the databases whose raw table makes the leaf's forgery a fresh covered digest. When the forged
  input lies in the domain, the terminal coverage call is one basis read, diagonal in the
  decompressed basis; otherwise it makes no query.
* `Serial.dominate_of_good`: on a good key, the stock acceptance weight of an ordinary leaf is at
  most its verifier-hit, stop-and-key, FreshCoveredDigest and target-read charges. When the forged
  randomizer is the key, the stop-and-key charge takes the whole trace. Otherwise each accepting
  database with positive weight has a signing log that tracks it
  (`readoutDiag_projectedHistoryRun_stopBeforeQuery_eq_zero`), so `Serial.stockAccept_cases`
  places it in one of the three other events.
-/

public section

open Quantum Matrix
open scoped ENNReal Kronecker ComplexOrder

namespace SLHDSA.SHAKE128s.CanonicalOverlay

open ForsCoverage HiddenVerifier

/-! ## The FreshCoveredDigest readout -/

/-- The FreshCoveredDigest predicate reads its table only at the forged message-digest input. -/
theorem freshCoveredDigest_congr {setup : Setup} {base base' : Bytes → HashOutput}
    {memo : Bytes → Digest} {served : List HashOutput} {forge : Game.Forgery}
    {log : Game.SigningLog} {frame : Bytes} {sig : Signature}
    (framed : forge.message.frame = some frame)
    (parsed : Signature.fromBytes? forge.signature = some sig)
    (agree : base (Hashing.messageInput sig.randomizer setup.pk frame) =
      base' (Hashing.messageInput sig.randomizer setup.pk frame)) :
    FreshCoveredDigest setup base memo served forge log ↔
      FreshCoveredDigest setup base' memo served forge log := by
  constructor
  · rintro ⟨frame', sig', framed', parsed', rest⟩
    obtain rfl : frame' = frame := Option.some.inj (framed'.symm.trans framed)
    obtain rfl : sig' = sig := Option.some.inj (parsed'.symm.trans parsed)
    exact ⟨frame', sig', framed', parsed', by simpa only [agree] using rest⟩
  · rintro ⟨frame', sig', framed', parsed', rest⟩
    obtain rfl : frame' = frame := Option.some.inj (framed'.symm.trans framed)
    obtain rfl : sig' = sig := Option.some.inj (parsed'.symm.trans parsed)
    exact ⟨frame', sig', framed', parsed', by simpa only [← agree] using rest⟩

open Classical in
/-- **The FreshCoveredDigest mass is a decompressed readout.** The FreshCoveredDigest mass of a
wire leaf on a joint state is the total decompressed weight of the databases whose raw table makes
the leaf's forgery a fresh covered digest. -/
theorem freshCoveredFinish_eq_sum (D : Finset Bytes) (setup : Setup) {W : QReg} (U : QReg)
    (y : QuantumComp₂.Leaf W (Game.Forgery × Game.SigningLog) U) (served : List HashOutput)
    (σ : Matrix (U × Database D DigestBits) (U × Database D DigestBits) ℂ) :
    freshCoveredFinish D setup U y served σ = ENNReal.ofReal (∑ f, if FreshCoveredDigest setup
      (databaseBase D f) (loggedNonce y.2.2) served y.2.1 y.2.2 then readoutDiag σ f else 0) := by
  obtain ⟨rfl, forge, log⟩ := y
  rw [freshCoveredFinish_mk]
  congr 1
  dsimp only
  by_cases some_parsed : ∃ frame sig, forge.message.frame = some frame ∧
      Signature.fromBytes? forge.signature = some sig
  swap
  · have unparsed : ∀ frame sig, forge.message.frame = some frame →
        Signature.fromBytes? forge.signature ≠ some sig :=
      fun frame sig hf hs => some_parsed ⟨frame, sig, hf, hs⟩
    rw [Finset.sum_eq_zero fun f _ =>
        ite_eq_right_iff.mpr fun ⟨frame, sig, hf, hs, _⟩ => absurd hs (unparsed frame sig hf),
      terminalCoverageCall_of_not_parsed D U setup _ served forge log unparsed,
      QuantumRuntime.run₂_pure, SubInstrument.branch_pure_of_ne (by decide), LinearMap.zero_apply,
      Matrix.trace_zero, Complex.zero_re]
  obtain ⟨frame, sig, framed, parsed⟩ := some_parsed
  rw [terminalCoverageCall_of_parsed D U setup _ served forge log framed parsed]
  by_cases hp : Hashing.messageInput sig.randomizer setup.pk frame ∈ D
  · rw [coverageRead_of_mem D U _ hp]
    simp only [QuantumRuntime.run₂_bind, QuantumRuntime.run₂_pure,
      SubInstrument.bind, DSubInstrument.branch_bind_apply, tsum_fintype, Matrix.trace_sum,
      Complex.re_sum]
    have hrhs : (∑ f, if FreshCoveredDigest setup (databaseBase D f) (loggedNonce log) served
          forge log then readoutDiag σ f else 0) =
        ∑ i : DigestBits, ∑ f, if (f ⟨_, hp⟩).getD 0 = i then
          (if FreshCoveredDigest setup (fun _ => bitsEquiv.symm i) (loggedNonce log) served
            forge log then readoutDiag σ f else 0) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
      refine if_congr (freshCoveredDigest_congr framed parsed ?_) rfl rfl
      exact rawBase_val D f.lookup ⟨_, hp⟩
    rw [hrhs]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hq : FreshCoveredDigest setup (fun _ => bitsEquiv.symm i) (loggedNonce log) served
      forge log
    · simp only [hq, decide_true, SubInstrument.branch_pure_self, LinearMap.id_apply, ite_true]
      rw [branch_compressedBasisRead_eq_conj, compressedBasisReadBlock_eq_decompressedDiagonal,
        re_trace_conj_decompressedDiagonal_indicator]
    · simp only [hq, decide_false, ite_false, ite_self, Finset.sum_const_zero]
      rw [SubInstrument.branch_pure_of_ne (by decide), LinearMap.zero_apply, Matrix.trace_zero,
        Complex.zero_re]
  · rw [coverageRead_of_notMem D U _ hp, QuantumRuntime.run₂_pure]
    have hconst : ∀ f, FreshCoveredDigest setup (databaseBase D f) (loggedNonce log) served forge
        log ↔ FreshCoveredDigest setup (fun _ => Classical.arbitrary HashOutput) (loggedNonce log)
          served forge log := fun f =>
      freshCoveredDigest_congr framed parsed (by rw [databaseBase, rawBase_of_notMem _ _ hp])
    simp only [hconst]
    by_cases hq : FreshCoveredDigest setup (fun _ => Classical.arbitrary HashOutput)
      (loggedNonce log) served forge log
    · simp only [hq, decide_true, SubInstrument.branch_pure_self, LinearMap.id_apply, ite_true]
      exact (sum_readoutDiag σ).symm
    · simp only [hq, decide_false, ite_false, Finset.sum_const_zero]
      rw [SubInstrument.branch_pure_of_ne (by decide), LinearMap.zero_apply, Matrix.trace_zero,
        Complex.zero_re]

namespace Serial

open QuantumGame QuantumComp
open SLHDSA.SHAKE128s.CanonicalGraph (Cells Padding)

variable {B : ℕ} {E : QReg} (a : Adversary B E (PublicKeyCore FIPS205.core))

/-! ## Domination at a key -/

/-- The projected leaf states are positive semidefinite. -/
theorem projectedLeafState_posSemidef (memo : Bytes → Digest) (seed : Digest) (pad : Padding)
    (ck : Cells × Digest) (b : List HashOutput × (Σ U, StockLeaf B E U ⊕ Unit)) :
    (projectedLeafState a memo seed pad ck b).PosSemidef :=
  (projectedHistoryRun (domain a) (address a) (setup seed pad ck.1) memo
    LocalSig.Interp.instruments (cut a memo seed pad ck) []).posSemidef_branch_apply b
      (start_posSemidef a)

/-- **Signing-log support of a projected leaf.** On a good key, a decompressed database whose
message-digest cells do not reproduce the signing log of an ordinary leaf has zero weight in the
leaf's projected state. -/
theorem readoutDiag_projectedLeafState_eq_zero (t : suffixes a → HashOutput) (seed : Digest)
    (pad : Padding) (ck : Cells × Digest) (good : (⟨ck.2, seed, (ck.1, pad)⟩ : Setup).Good)
    (h : List HashOutput) (U : QReg) (w : StockLeaf B E U) (f : Database (domain a) DigestBits)
    (bad : ¬ SigningLogTracks (setup seed pad ck.1) (databaseBase (domain a) f) (memo a t) w.2.2
      h) :
    readoutDiag (projectedLeafState a (memo a t) seed pad ck (h, ⟨U, .inl w⟩)) f = 0 :=
  readoutDiag_projectedHistoryRun_stopBeforeQuery_eq_zero (domain a) (address a)
    (setup seed pad ck.1) good.2 (memo a t) (a.main (Bridge.pkMap (setup seed pad ck.1).pk))
    (fun i _ => signingAlias (memo a t) ck.2 i) (start a) h U w f bad

open Classical in
/-- **Domination at a good key.** On a good key, the stock acceptance weight of an ordinary leaf
is at most its verifier-hit, stop-and-key and FreshCoveredDigest charges plus the weight of a first
verifier read of a projected target cell holding a target value or blank. -/
theorem dominate_of_good (t : suffixes a → HashOutput) (seed : Digest) (pad : Padding)
    (ck : Cells × Digest) (good : (⟨ck.2, seed, (ck.1, pad)⟩ : Setup).Good)
    (h : List HashOutput) (U : QReg) (w : StockLeaf B E U) :
    ENNReal.ofReal (MatrixMap.conj
        (stockEffect (domain a) (tape a t) (setup seed pad ck.1) ck.2 (h, ⟨U, .inl w⟩))
        (projectedLeafState a (memo a t) seed pad ck (h, ⟨U, .inl w⟩))).trace.re ≤
      hitCharge a (verifierBase a t seed) leafForgery (memo a t) seed pad ck (h, ⟨U, .inl w⟩) +
        stopKeyCharge a forgedRandomizer (memo a t) seed pad ck (h, ⟨U, .inl w⟩) +
        freshCoveredCharge a (memo a t) seed pad ck (h, ⟨U, .inl w⟩) +
      ENNReal.ofReal (MatrixMap.conj ((1 : Matrix U U ℂ) ⊗ₖ
        readoutKraus (TargetRead (projectedTargets (domain a) (setup seed pad ck.1) h)
          (firstVerifierRead a t seed pad ck (h, ⟨U, w⟩))))
        (projectedLeafState a (memo a t) seed pad ck (h, ⟨U, .inl w⟩))).trace.re := by
  set σ := projectedLeafState a (memo a t) seed pad ck (h, ⟨U, .inl w⟩) with hσdef
  have hd : ∀ f, 0 ≤ readoutDiag σ f :=
    readoutDiag_nonneg (projectedLeafState_posSemidef a _ _ _ _ _)
  set acc := stockAccept (domain a) (tape a t) (setup seed pad ck.1) ck.2 (h, ⟨U, w⟩)
  set TR := TargetRead (projectedTargets (domain a) (setup seed pad ck.1) h)
    (firstVerifierRead a t seed pad ck (h, ⟨U, w⟩))
  set hit := fun f => VerifierHit (verifierBase a t seed ck.2 f) (setup seed pad ck.1) h w.2.1
  set FC := fun f => FreshCoveredDigest (setup seed pad ck.1) (databaseBase (domain a) f)
    (loggedNonce w.2.2) h w.2.1 w.2.2
  have nn : ∀ (p : Database (domain a) DigestBits → Prop) [DecidablePred p],
      0 ≤ ∑ f, (if p f then readoutDiag σ f else 0) := fun p _ =>
    Finset.sum_nonneg fun f _ => by split_ifs <;> simp [hd f]
  rw [stockEffect_inl, re_trace_conj_readoutKraus_eq_sum, re_trace_conj_readoutKraus_eq_sum]
  by_cases hk : forgedRandomizer (h, ⟨U, w⟩) = some ck.2
  · have hstop : stopKeyCharge a forgedRandomizer (memo a t) seed pad ck (h, ⟨U, .inl w⟩) =
        ENNReal.ofReal σ.trace.re := by
      simp [stopKeyCharge, acceptStopped_inl, hk, hσdef]
    have hle : ∑ f, (if acc f then readoutDiag σ f else 0) ≤ σ.trace.re := by
      rw [← sum_readoutDiag]
      exact Finset.sum_le_sum fun f _ => by split_ifs <;> simp [hd f]
    calc ENNReal.ofReal (∑ f, if acc f then readoutDiag σ f else 0)
        ≤ stopKeyCharge a forgedRandomizer (memo a t) seed pad ck (h, ⟨U, .inl w⟩) :=
          hstop ▸ ENNReal.ofReal_le_ofReal hle
      _ ≤ _ := le_self_add.trans' (le_self_add.trans' le_add_self)
  have point : ∀ f, (if acc f then readoutDiag σ f else 0) ≤
      ((if hit f then readoutDiag σ f else 0) + (if FC f then readoutDiag σ f else 0)) +
        (if TR f then readoutDiag σ f else 0) := by
    intro f
    have h0 : ∀ (p : Prop) [Decidable p], 0 ≤ (if p then readoutDiag σ f else 0) := fun p _ => by
      split_ifs <;> simp [hd f]
    by_cases hz : readoutDiag σ f = 0
    · rw [hz]
      simp
    by_cases hacc : acc f
    · have tracks : SigningLogTracks (setup seed pad ck.1) (databaseBase (domain a) f)
          (memo a t) w.2.2 h :=
        by_contra fun bad => hz (readoutDiag_projectedLeafState_eq_zero a t seed pad ck good h U w
          f bad)
      rw [ite_eq_left hacc]
      rcases stockAccept_cases a t seed pad ck good h U w f hacc tracks hk with hh | ht | hf
      · have : (if hit f then readoutDiag σ f else 0) = readoutDiag σ f := ite_eq_left hh
        linarith [h0 (FC f), h0 (TR f)]
      · have : (if TR f then readoutDiag σ f else 0) = readoutDiag σ f := ite_eq_left ht
        linarith [h0 (FC f), h0 (hit f)]
      · have : (if FC f then readoutDiag σ f else 0) = readoutDiag σ f := ite_eq_left hf
        linarith [h0 (hit f), h0 (TR f)]
    · rw [ite_eq_right hacc]
      linarith [h0 (hit f), h0 (FC f), h0 (TR f)]
  have hsum := Finset.sum_le_sum fun f (_ : f ∈ Finset.univ) => point f
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have hhit : hitCharge a (verifierBase a t seed) leafForgery (memo a t) seed pad ck
      (h, ⟨U, .inl w⟩) = ENNReal.ofReal (∑ f, if hit f then readoutDiag σ f else 0) := by
    rw [hitCharge, verifierHitReadout_eq_sum]
    rfl
  have hfc : freshCoveredCharge a (memo a t) seed pad ck (h, ⟨U, .inl w⟩) =
      ENNReal.ofReal (∑ f, if FC f then readoutDiag σ f else 0) := by
    rw [freshCoveredCharge, unstoppedWeight_inl]
    exact freshCoveredFinish_eq_sum (domain a) _ U w h σ
  rw [hhit, hfc]
  calc ENNReal.ofReal (∑ f, if acc f then readoutDiag σ f else 0)
      ≤ ENNReal.ofReal ((∑ f, if hit f then readoutDiag σ f else 0) +
          (∑ f, if FC f then readoutDiag σ f else 0) +
          ∑ f, if TR f then readoutDiag σ f else 0) := ENNReal.ofReal_le_ofReal hsum
    _ = ENNReal.ofReal (∑ f, if hit f then readoutDiag σ f else 0) +
          ENNReal.ofReal (∑ f, if FC f then readoutDiag σ f else 0) +
          ENNReal.ofReal (∑ f, if TR f then readoutDiag σ f else 0) := by
        rw [ENNReal.ofReal_add (add_nonneg (nn hit) (nn FC)) (nn TR),
          ENNReal.ofReal_add (nn hit) (nn FC)]
    _ ≤ _ := by
        gcongr
        exact le_self_add

/-! ## The domination -/

/-- **The stock terminal domination.** The verifier tables `verifierBase`, the leaf forgeries, the
forged randomizers as key locators and the first verifier reads dominate the stock terminal effect
at every public seed, padding and suffix tape. -/
noncomputable def stockTerminalDomination (t : suffixes a → HashOutput) (seed : Digest)
    (pad : Padding) : StockTerminalDomination a t seed pad where
  base := verifierBase a t seed
  forge := leafForgery
  locate := forgedRandomizer
  reads := firstVerifierRead a t seed pad
  reads_off ck _ b m f f' p hp agree :=
    firstVerifierRead_eq_some_of_agree a t seed pad ck b m f f' p hp agree
  dominate ck good h U w := dominate_of_good a t seed pad ck good h U w

end Serial

end SLHDSA.SHAKE128s.CanonicalOverlay
