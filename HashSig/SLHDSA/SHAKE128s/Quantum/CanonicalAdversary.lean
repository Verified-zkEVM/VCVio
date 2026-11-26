/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import HashSig.SLHDSA.SHAKE128s.Quantum.CanonicalTerminal
public import HashSig.SLHDSA.SHAKE128s.Quantum.Runtime
import all HashSig.SLHDSA.SHAKE128s.Quantum.Game
import all HashSig.SLHDSA.SHAKE128s.Quantum.ForsCoverage
import HashSig.SLHDSA.SHAKE128s.Bridge.Encodings

/-!
# Wire adversaries on the canonical reference ports

The coherent register carries every byte in the original window. A classical request
passes the returned wire signature to the adversary. The reference interpreter retains
the digest draw in its own ledger, including on a branch with subsequent quantum queries.
-/

public section

open Quantum OracleComp OracleSpec
open scoped BigOperators

namespace SLHDSA.SHAKE128s.CanonicalOverlay

open QuantumGame
open SLHDSA.SHAKE128s.CanonicalGraph (Cells Padding)

/-- The big-endian wire answer and its full 240-bit response register. -/
noncomputable def answerBits : FIPS205.Answer ≃ ForsCoverage.DigestBits :=
  Bridge.answerEquiv.symm.trans ForsCoverage.bitsEquiv

private theorem encode_xor (u v : HashOutput) :
    Bridge.answerEquiv (u ^^^ v) = xorAnswer (Bridge.answerEquiv u) (Bridge.answerEquiv v) := by
  ext i hi
  have get (w : HashOutput) :
      (Bridge.answerEquiv w)[i] = UInt8.ofBitVec
        (w.extractLsb' (8 * (messageDigestBytes - 1 - i)) 8) := by
    rw [← Vector.getElem_toList]
    rotate_left
    · simp only [Vector.length_toList]
      exact hi
    simp only [Bridge.toList_answerEquiv, bytesBE, List.getElem_reverse, List.length_ofFn,
      List.getElem_ofFn]
  simp only [xorAnswer, Vector.getElem_ofFn, get, BitVec.extractLsb'_xor]
  rfl

/-- Bytewise XOR transports to the additive reference-port response on every target value. -/
theorem answerBits_xor (a : FIPS205.Answer) (v : HashOutput) :
    answerBits (xorAnswer a (Bridge.answerEquiv v)) = answerBits a + ForsCoverage.bitsEquiv v := by
  obtain ⟨u, rfl⟩ := Bridge.answerEquiv.surjective a
  rw [← encode_xor]
  simp [answerBits, ForsCoverage.bitsEquiv_xor]

variable {B : ℕ} {E : QReg}

private abbrev Wire (B : ℕ) (E : QReg) :=
  QComp (referenceSpec (QuantumGame.Address B)) (QReg.of (Workspace B E)) (QReg.of (Workspace B E))

/-- Relabel the wire answer in place, leaving the raw address and spectator unchanged. -/
noncomputable def exposeWire (B : ℕ) (E : QReg) :
    Workspace B E ≃ (QuantumGame.Address B × ForsCoverage.DigestBits) × E :=
  ((Equiv.refl _).prodCongr answerBits).prodCongr (Equiv.refl E)

/-- The transported coherent permutation agrees with the game's permutation at every
basis state of the address, target and spectator. -/
theorem exposeWire_queryPerm (table : QuantumGame.Address B → HashOutput) (w : Workspace B E) :
    exposeWire B E ((queryPerm (Bridge.answerEquiv ∘ table)).prodCongr (Equiv.refl E) w) =
      ((oracleEquiv (ForsCoverage.bitsEquiv ∘ table)).prodCongr (Equiv.refl E))
        (exposeWire B E w) := by
  exact Prod.ext (Prod.ext rfl (answerBits_xor _ _)) rfl

/-- Compile a classical block with private coins, basis reads, and signature-only
responses. Every direct raw query supplies its proof of membership in the byte window. -/
private noncomputable def block (E : QReg) {α : Type} :
    (p : OracleComp (Game.World FIPS205.Answer + Game.SigningSpec) α) → Fits B p →
      Game.SigningLog → Wire B E (α × Game.SigningLog) :=
  OracleComp.construct (fun a _ log => pure (a, log)) fun t _ next => match t with
  | .inl (.inl n) => fun h log => do
    let a ← QComp.coinImpl _ _ n
    next a (((allQueriesSatisfy_query_bind_iff ..).mp h).2 a) log
  | .inl (.inr raw) => fun h log => do
    let hw := ((allQueriesSatisfy_query_bind_iff ..).mp h).1
    let a := (QuantumGame.Address.exists_bytes (B := B) raw hw).choose
    let bytes ← QComp.callBasis (spec := referenceSpec (QuantumGame.Address B)) (.inl ()) _
      (a, 0) (fun out _ => answerBits.symm out.2)
    next bytes (((allQueriesSatisfy_query_bind_iff ..).mp h).2 bytes) log
  | .inr msg => fun h log => do
    let sig ← QComp.callBasis (spec := referenceSpec (QuantumGame.Address B)) (.inr msg) _
      () (fun _ r => r.2)
    next sig (((allQueriesSatisfy_query_bind_iff ..).mp h).2 sig) (log ++ [⟨msg, sig⟩])

/-- Run the original adaptive adversary syntax on the reference ports. The classical
output retains the forgery and ordered signing log. The workspace is carried to the end. -/
noncomputable def wireProgram : Program B E → Game.SigningLog →
    QComp (referenceSpec (QuantumGame.Address B))
    (QReg.of (Workspace B E)) (QReg.of (Workspace B E)) (Game.Forgery × Game.SigningLog)
  | .finish g, log => pure (g, log)
  | .block p h k, log => block E p h log >>= fun z => wireProgram (k z.1) z.2
  | .hash k, log => QuantumComp₂.bind
      (QuantumComp₂.query (spec := referenceSpec (QuantumGame.Address B))
        (A := QReg.of (Workspace B E)) (.inl ()) E (exposeWire B E)) fun _ =>
      QuantumComp₂.bind (QComp.act (B := QReg.of (Workspace B E))
        (SubInstrument.relabel (exposeWire B E).symm)) fun _ =>
        wireProgram k log
  | .act op k, log => QComp.act op >>= fun b => wireProgram (k b) log

/-- A signing request passes only the returned signature bytes to its continuation and
appends exactly that request and reply to the adversary's ordered log. -/
theorem wireProgram_sign (msg : Message) (k : Option Bytes → Program B E) (log : Game.SigningLog) :
    wireProgram (Program.sign msg k) log =
      (QComp.callBasis (spec := referenceSpec (QuantumGame.Address B)) (.inr msg)
        (QReg.of (Workspace B E)) () (fun _ r => r.2)) >>= fun sig =>
          wireProgram (k sig) (log ++ [⟨msg, sig⟩]) := by
  simp only [Program.sign, wireProgram, block, OracleComp.construct_query, bind_assoc, pure_bind]

private theorem block_bound {α : Type}
    (p : OracleComp (Game.World FIPS205.Answer + Game.SigningSpec) α) (fits : Fits B p)
    (E : QReg) (log : Game.SigningLog) {q : ℕ} (cap : IsQueryBoundP p
      (SignatureAlg.IsHashQuery (hs := Bytes →ₒ FIPS205.Answer) (M := Message)
        (S := Option Bytes)) q) : (block E p fits log).IsQueryBoundAt (.inl ()) q := by
  classical
  induction p using OracleComp.inductionOn generalizing q log with
  | pure a => exact QuantumComp.isQueryBoundAt_pure ..
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at cap
    rcases t with (n | raw) | msg
    · rw [block, OracleComp.construct_query_bind]
      exact QuantumComp₂.isQueryBoundAt_bind (QComp.isQueryBound_coinImpl n (fun _ => 0) _)
        (fun y => ih y _ _ (q := q) (by simpa [SignatureAlg.IsHashQuery] using cap.2 y)) |>.mono
        (by change 0 + q ≤ q; omega)
    · rw [block, OracleComp.construct_query_bind]
      have hp : 0 < q := by simpa [SignatureAlg.IsHashQuery] using cap.1
      refine (QuantumComp₂.isQueryBoundAt_bind
        (QComp.isQueryBound_callBasis (spec := referenceSpec (QuantumGame.Address B))
          (p := .inl ()) (b := fun _ => 1) Nat.one_pos _ _ _ (.inl ()))
        (fun y => ih y _ _ (q := q - 1)
          (by simpa [SignatureAlg.IsHashQuery] using cap.2 y))).mono ?_
      change 1 + (q - 1) ≤ q
      omega
    · rw [block, OracleComp.construct_query_bind]
      let cost : (referenceSpec (QuantumGame.Address B)).Port → ℕ :=
        Sum.elim (fun _ => 0) (fun _ => 1)
      refine (QuantumComp₂.isQueryBoundAt_bind
        (QComp.isQueryBound_callBasis (spec := referenceSpec (QuantumGame.Address B))
          (p := .inr msg) (b := cost) Nat.one_pos _ _ _ (.inl ()))
        (fun y => ih y _ _ (q := q) (by simpa [SignatureAlg.IsHashQuery] using cap.2 y))).mono ?_
      change 0 + q ≤ q
      omega

/-- A source direct-query cap transfers to the selected port independently of the signing cap. -/
theorem wireProgram_queryBound (p : Program B E) (log : Game.SigningLog) {q s : ℕ}
    (hp : p.Within q s) :
    (wireProgram p log).IsQueryBoundAt (.inl ()) q := by
  induction p generalizing q s log with
  | finish g => exact QuantumComp.isQueryBoundAt_pure ..
  | block calls fits k ih =>
    obtain ⟨d, hd, n, _, hq, _, hk⟩ := hp
    rw [wireProgram]
    exact (QuantumComp₂.isQueryBoundAt_bind (block_bound calls fits E log hq)
      (fun z => ih z.1 z.2 (hk z.1))).mono (by omega)
  | hash k ih =>
    obtain ⟨hq, hk⟩ := hp
    rw [wireProgram]
    have hg := (QuantumComp₂.isQueryBound_query_iff
      (spec := referenceSpec (QuantumGame.Address B)) (L := LocalSig.instruments.{0})
      (A := QReg.of (Workspace B E))
      (.inl ()) E (exposeWire B E) (fun _ => 1)).mpr Nat.one_pos
    refine (QuantumComp₂.isQueryBoundAt_bind (hg (.inl ())) (fun _ => ?_)).mono
      (show 1 + (q - 1) ≤ q by omega)
    apply (QComp.isQueryBoundAt_act_bind_iff ..).mpr
    exact fun _ => ih log hk
  | act op k ih =>
    rw [wireProgram]
    apply (QComp.isQueryBoundAt_act_bind_iff ..).mpr
    exact fun b => ih b log (hp b)

variable (adv : Adversary B E (PublicKeyCore FIPS205.core)) (base : Bytes → HashOutput)
  (memo : Bytes → Digest) (prf publicSeed : Digest) (padding : Padding)

/-- Squared root charge from the accumulated direct-query mass and the terminal verifier
event on the same canonical reference distribution. -/
noncomputable def wireReferenceCharge (q : ℕ) : ℝ :=
  let program := fun pk => wireProgram (E := E) (adv.main (Bridge.pkMap pk)) []
  let initial := adv.initial.prod (SubState.basis ())
  let D := 𝔼 cells : Cells, ∑' rank : ℕ,
    directMatchMass QuantumGame.Address.bytes base memo .instruments program [] initial
      ⟨prf, publicSeed, (cells, padding)⟩ rank
  let T := 𝔼 cells : Cells,
    verifierHitMass QuantumGame.Address.bytes base memo .instruments program [] initial
      (fun b => b.2.2.1) ⟨prf, publicSeed, (cells, padding)⟩
  (2 * Real.sqrt (q * D) + Real.sqrt T) ^ 2

/-- For any direct byte window, the canonical reference charge depends on the source direct
cap and the verifier cap. Signing requests may change both the ledger and the terminal output. -/
theorem wireReferenceCharge_le (q s : ℕ) (cap : ∀ pk, (adv.main pk).Within q s) :
    wireReferenceCharge adv base memo prf publicSeed padding q ≤
      (2 * q + Real.sqrt 3929) ^ 2 / 2 ^ 128 := by
  unfold wireReferenceCharge
  extract_lets program initial D T
  have hd : D ≤ q * (initial.matrix.trace.re / 2 ^ 128) :=
    expect_total_directMatchMass_le QuantumGame.Address.bytes base memo .instruments program
      [] initial prf publicSeed padding q
      (fun pk => wireProgram_queryBound (E := E) _ [] (cap (Bridge.pkMap pk)))
  have ht : T ≤ 3929 * (initial.matrix.trace.re / 2 ^ 128) :=
    expect_verifierHitMass_le QuantumGame.Address.bytes base memo .instruments program
      [] initial (fun b => b.2.2.1) prf publicSeed padding
  have hd' : (q : ℝ) * D ≤ ((q : ℝ) / 2 ^ 64) ^ 2 := by
    calc
      _ ≤ q * (q * (1 / 2 ^ 128 : ℝ)) := by
        gcongr
        exact hd.trans (by gcongr; exact initial.trace_re_le_one)
      _ = _ := by ring
  have ht' : T ≤ (Real.sqrt 3929 / 2 ^ 64) ^ 2 := by
    calc
      _ ≤ 3929 * (1 / 2 ^ 128 : ℝ) := ht.trans (by gcongr; exact initial.trace_re_le_one)
      _ = _ := by rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3929)]; norm_num
  have rootD := (Real.sqrt_le_sqrt hd').trans_eq (Real.sqrt_sq (by positivity))
  have rootT := (Real.sqrt_le_sqrt ht').trans_eq (Real.sqrt_sq (by positivity))
  calc
    _ ≤ (2 * ((q : ℝ) / 2 ^ 64) + Real.sqrt 3929 / 2 ^ 64) ^ 2 := by gcongr
    _ = _ := by ring

/-- Reference charge for the benchmark of 2⁴⁸ direct calls and 2⁶⁴ signing requests. -/
theorem wireReferenceCharge_lt_at_benchmark
    (cap : ∀ pk, (adv.main pk).Within (2 ^ 48) (2 ^ 64)) :
    wireReferenceCharge adv base memo prf publicSeed padding (2 ^ 48) < 1 / 2 ^ 29 := by
  refine (wireReferenceCharge_le (E := E) adv base memo prf publicSeed padding _ _ cap).trans_lt ?_
  have hv : Real.sqrt 3929 ≤ 63 := Real.sqrt_le_iff.mpr (by norm_num)
  calc
    _ ≤ (2 * ((2 ^ 48 : ℕ) : ℝ) + 63) ^ 2 / 2 ^ 128 := by gcongr
    _ < _ := by norm_num

end SLHDSA.SHAKE128s.CanonicalOverlay
