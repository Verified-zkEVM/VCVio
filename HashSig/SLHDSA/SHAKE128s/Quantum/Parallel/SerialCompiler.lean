/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.ForsWire
public import HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.Adversary

/-!
# Serial adversaries on the parallel wire ports

A coherent query uses one lane. A classical hash read prepares and measures
that lane beside the private workspace. Signing replies pass directly to
the continuation. The wire experiment retains the ordered log.
-/

public section
open Quantum OracleComp OracleSpec
namespace SLHDSA.SHAKE128s.CanonicalOverlay.Wire
open QuantumComp ForsCoverage
namespace Serial

variable {B : ℕ} {A C E : QReg}

/-- A finite local instrument followed by an outcome-dependent continuation. -/
@[expose] noncomputable def step {α : Type} [Finite α] (op : SubInstrument A C α)
    (next : α → Program B C) : Program B A :=
  primBind ⟨⟨α, fun _ => C, op⟩, inferInstanceAs (Finite α)⟩ next

/-- A single classical hash read in a fresh batch register. -/
@[expose] noncomputable def read (a : QuantumGame.Address B)
    (next : FIPS205.Answer → Program B A) : Program B A :=
  step (C := QReg.of ((ports B |>.In (.inl 1)) × A))
    (QComp.callBasisPrep.{0,0,0} (spec := ports B) (.inl 1) A (fun _ => (a, 0))) fun _ =>
    queryBind (.inl 1) A (Equiv.refl _) fun r =>
      step (A := QReg.of ((ports B |>.Out (.inl 1)) × A))
        (QComp.callBasisMeasure (spec := ports B) (.inl 1) A
          (fun out _ => answerBits.symm (out 0).2) r) next

/-- Classical signing leaves the held register unchanged. -/
@[expose] noncomputable def sign (m : Message) (next : Option Bytes → Program B A) :
    Program B A :=
  queryBind (.inr m) A (Equiv.uniqueProd A Unit).symm fun r =>
    step (A := QReg.of (Unit × A)) (SubInstrument.relabel (Equiv.uniqueProd A Unit))
      (fun _ => next r)

/-- Compile the classical oracle tree, including its private uniform draws. -/
@[expose] noncomputable def block {α : Type} :
    (p : OracleComp (Game.World FIPS205.Answer + Game.SigningSpec) α) → QuantumGame.Fits B p →
      (α → Program B A) → Program B A :=
  OracleComp.construct (fun a _ k => k a) fun t _ next => match t with
  | .inl (.inl n) => fun h k =>
    step (C := A) (SubInstrument.uniform (Fin (n + 1)) A) fun a =>
      next a (((allQueriesSatisfy_query_bind_iff ..).mp h).2 a) k
  | .inl (.inr raw) => fun h k =>
    let hw := ((allQueriesSatisfy_query_bind_iff ..).mp h).1
    read (QuantumGame.Address.exists_bytes (B := B) raw hw).choose fun a =>
      next a (((allQueriesSatisfy_query_bind_iff ..).mp h).2 a) k
  | .inr m => fun h k =>
    sign m fun r => next r (((allQueriesSatisfy_query_bind_iff ..).mp h).2 r) k

/-- The serial workspace with its byte target encoded in one batch lane. -/
@[expose] noncomputable def lane (B : ℕ) (E : QReg) :
    QuantumGame.Workspace B E ≃ (Fin 1 → QuantumGame.Address B × DigestBits) × E :=
  (exposeWire B E).trans ((Equiv.funUnique (Fin 1) _).symm.prodCongr (Equiv.refl E))

/-- Each serial hash gate becomes one batch followed by the inverse basis change. -/
@[expose] noncomputable def compile (E : QReg) :
    QuantumGame.Program B E → Program B (QReg.of (QuantumGame.Workspace B E))
  | .finish g => QuantumComp.pure g
  | .block p h k => block p h fun a => compile E (k a)
  | .hash k => queryBind (.inl 1) E (lane B E) fun _ =>
    step (A := QReg.of ((ports B |>.Out (.inl 1)) × E))
      (C := QReg.of (QuantumGame.Workspace B E)) (SubInstrument.relabel (lane B E).symm) fun _ =>
        compile E k
  | .act op k => step (C := QReg.of (QuantumGame.Workspace B E)) op fun a => compile E (k a)

variable (c : ℕ ⊕ Message → ℕ) (t : ℕ) (hs : ∀ m, c (.inr m) = t)

include hs in
private theorem block_cost {α : Type}
    (p : OracleComp (Game.World FIPS205.Answer + Game.SigningSpec) α) (fits : QuantumGame.Fits B p)
    (next : α → Program B A) {q s n : ℕ}
    (hash : IsQueryBoundP p (SignatureAlg.IsHashQuery (hs := Bytes →ₒ FIPS205.Answer)
      (M := Message) (S := Option Bytes)) q)
    (signing : IsQueryBoundP p (SignatureAlg.IsSignQuery (hs := Bytes →ₒ FIPS205.Answer)
      (M := Message) (S := Option Bytes)) s)
    (cont : ∀ x, (next x).IsQueryChargeBound c n) :
    (block p fits next).IsQueryChargeBound c (q * c (.inl 1) + s * t + n) := by
  classical
  induction p using OracleComp.inductionOn generalizing q s with
  | pure x => exact (cont x).mono (by omega)
  | query_bind i k ih =>
    rw [isQueryBoundP_query_bind_iff] at hash signing
    rw [block, OracleComp.construct_query_bind]
    rcases i with (u | raw) | m
    · simp only [step]
      rw [isQueryChargeBound_primBind_iff]
      intro a
      exact ih a _ (by simpa [SignatureAlg.IsHashQuery] using hash.2 a)
        (by simpa [SignatureAlg.IsSignQuery] using signing.2 a)
    · have pos : 0 < q := by simpa [SignatureAlg.IsHashQuery] using hash.1
      obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
      simp only [read, step, Nat.succ_mul]
      rw [isQueryChargeBound_primBind_iff]
      intro _
      rw [isQueryChargeBound_queryBind_iff]
      refine ⟨by omega, fun _ => ?_⟩
      rw [isQueryChargeBound_primBind_iff]
      intro a
      exact (ih a _ (q := q) (s := s) (by simpa [SignatureAlg.IsHashQuery] using hash.2 a)
        (by simpa [SignatureAlg.IsSignQuery] using signing.2 a)).mono (by omega)
    · have pos : 0 < s := by simpa [SignatureAlg.IsSignQuery] using signing.1
      obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
      simp only [sign, step, Nat.succ_mul]
      erw [isQueryChargeBound_queryBind_iff, hs]
      refine ⟨by omega, fun a => ?_⟩
      erw [isQueryChargeBound_primBind_iff]
      intro _
      exact (ih a _ (q := q) (s := s) (by simpa [SignatureAlg.IsHashQuery] using hash.2 a)
        (by simpa [SignatureAlg.IsSignQuery] using signing.2 a)).mono (by omega)

include hs in
/-- A hash costs one singleton batch and a signing attempt costs one signing call.
The continuation receives the unused portion of both budgets. -/
theorem cost (E : QReg) (p : QuantumGame.Program B E) {q s : ℕ} (h : p.Within q s) :
    (compile E p).IsQueryChargeBound c (q * c (.inl 1) + s * t) := by
  induction p generalizing q s with
  | finish => exact isQueryChargeBound_pure ..
  | block calls fits k ih =>
    obtain ⟨q', hq, s', ht, hhash, hsign, hk⟩ := h
    rw [compile]
    refine (block_cost c t hs calls fits _ hhash hsign (fun a => ih a (hk a))).mono ?_
    rw [Nat.sub_mul, Nat.sub_mul]
    have := Nat.mul_le_mul_right (c (.inl 1)) hq
    have := Nat.mul_le_mul_right t ht
    omega
  | hash k ih =>
    obtain ⟨pos, hk⟩ := h
    obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    erw [compile, isQueryChargeBound_queryBind_iff, Nat.succ_mul]
    refine ⟨by omega, fun _ => ?_⟩
    erw [step, isQueryChargeBound_primBind_iff]
    exact fun _ => (ih hk).mono (by simp; omega)
  | act op k ih =>
    rw [compile, step, isQueryChargeBound_primBind_iff]
    exact fun a => ih a (h a)

end Serial
end SLHDSA.SHAKE128s.CanonicalOverlay.Wire
