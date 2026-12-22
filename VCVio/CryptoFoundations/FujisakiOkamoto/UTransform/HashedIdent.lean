/-
Copyright (c) 2026 Skas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skas
-/

module

public import VCVio.CryptoFoundations.FujisakiOkamoto.TTransformHop
public import VCVio.CryptoFoundations.FujisakiOkamoto.UTransform.Reductions
public import VCVio.CryptoFoundations.FujisakiOkamoto.UTransform.HashedIdentHandlers
public import VCVio.CryptoFoundations.FujisakiOkamoto.UTransform.HashedIdentCoins

/-!
# Identification of the hashed-challenge game G2 with `owPcaReduction`

This file defines the game G2 of the hashed-challenge hop: the IND-CCA experiment with the
challenge message `m*` drawn ahead of the pre-challenge phase, the coin table `g` drawn eagerly, and
the hash ciphertext table `T` kept lazily in the logged state of `owPcaReduction`.

* `hashedG2Trace`: one run of G2, returning `(m*, flag, log, guess)`, where `flag` says that
  `m*` decrypts correctly under the secret key, `log` is the list of hash-queried messages, and
  `guess` is the first logged message accepted by the plaintext-checking oracle against `c*`.
* `hashedG2Run`: the Boolean event `m* ∈ log ∧ flag`, the game consumed by the coupling.

The outcome lemma `hashedG2Run_le_guess` shows that the event implies the reduction's guess is
`m*`, so that its probability is bounded by the probability of the guess being correct.
-/

public section

open OracleComp OracleSpec ENNReal
open KEMScheme PRFScheme

namespace FujisakiOkamoto.UTransformSecurity

variable {M PK SK R C KPRF K : Type}
  [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K]
  {pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C} {prf : PRFScheme KPRF C K}

/-! ## The G2 game -/

/-- One run of game G2. The challenge message `m*` and the keys are drawn first, then the coin
table `g`; the challenge is `c* = encrypt pk m* (g m*)`. Coins are read from `g`, the key of a
hash query on `m` is the lazy table entry at `encrypt pk m (g m)`, decapsulation is lazy on the
ciphertext, and the challenge key is the lazy entry at `c*`. The output is
`(m*, decide (decrypt sk c* = some m*), log, guess)`, where `guess` is the first logged message
accepted against `c*` by the table decryption. -/
@[expose]
noncomputable def hashedG2Trace [Fintype M] (adv : IND_CCA_Adversary (uKEM pke prf)) :
    ProbComp (M × Bool × List M × Option M) := do
  let (pk, sk) ← pke.keygen
  let mStar ← ($ᵗ M : ProbComp M)
  let g ← ($ᵗ (M → R) : ProbComp (M → R))
  let cStar := pke.encrypt pk mStar (g mStar)
  let coin : M → StateT (OwState M C K) ProbComp R := fun msg => do
    g2Log msg
    pure (g msg)
  let hk : M → StateT (OwState M C K) ProbComp K := fun msg => do
    g2Log msg
    g2Lazy ((C →ₒ K).randomOracle (pke.encrypt pk msg (g msg)))
  let dec : C → StateT (OwState M C K) ProbComp (Option K) := fun c =>
    some <$> g2Lazy ((C →ₒ K).randomOracle c)
  let chal : StateT (OwState M C K) ProbComp (C × K) := do
    let k ← g2Lazy ((C →ₒ K).randomOracle cStar)
    return (cStar, k)
  let (_, s) ← (ccaExp (m := StateT (OwState M C K) ProbComp) pk coin hk dec chal adv).run
    ((∅ : (C →ₒ K).QueryCache), ([] : List M))
  return (mStar, decide (pke.decrypt sk cStar = some mStar), s.2,
    s.2.find? fun msg => decide (TTransform.tableDecrypt pke pk sk g cStar = some msg))

/-- The G2 event: the challenge message is hash-queried and decrypts correctly under the secret
key. -/
@[expose]
noncomputable def hashedG2Run [Fintype M] (adv : IND_CCA_Adversary (uKEM pke prf)) :
    ProbComp Bool :=
  (fun z => decide (z.1 ∈ z.2.2.1 ∧ z.2.1 = true)) <$> hashedG2Trace adv

/-! ## Outcome -/

omit [SampleableType M] [SampleableType R] in
/-- If `m` decrypts correctly from its own encryption `c = encrypt pk m (g m)`, then the first
logged message accepted by the table decryption against `c` is `m`, whenever `m` is logged. -/
lemma find?_tableDecrypt_eq_of_mem (pk : PK) (sk : SK) (g : M → R) (m : M) (L : List M)
    (hdec : pke.decrypt sk (pke.encrypt pk m (g m)) = some m) (hm : m ∈ L) :
    L.find? (fun msg => decide (TTransform.tableDecrypt pke pk sk g
      (pke.encrypt pk m (g m)) = some msg)) = some m := by
  have hp : TTransform.tableDecrypt pke pk sk g (pke.encrypt pk m (g m)) = some m := by
    unfold TTransform.tableDecrypt
    rw [hdec]
    simp
  have hpred : ∀ x : M, decide (TTransform.tableDecrypt pke pk sk g
      (pke.encrypt pk m (g m)) = some x) = decide (x = m) := by
    intro x
    rw [hp]
    simp [eq_comm]
  simp only [hpred]
  induction L with
  | nil => simp at hm
  | cons a L ih =>
    by_cases ham : a = m
    · subst ham
      simp
    · have hmL : m ∈ L := by
        rcases List.mem_cons.1 hm with h | h
        · exact absurd h.symm ham
        · exact h
      simp [ham, ih hmL]

/-- Outcome of G2: the event `m* ∈ log ∧ decrypt c* = some m*` implies that the reduction's guess
is `m*`. Hence the event is bounded by the probability that the guess equals the challenge. -/
lemma hashedG2Trace_support [Fintype M] (adv : IND_CCA_Adversary (uKEM pke prf))
    (z : M × Bool × List M × Option M)
    (hz : z ∈ support (hashedG2Trace (pke := pke) (prf := prf) adv))
    (hflag : z.2.1 = true) (hmem : z.1 ∈ z.2.2.1) : z.2.2.2 = some z.1 := by
  simp only [hashedG2Trace, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨⟨pk, sk⟩, -, m, -, g, -, ⟨_, s⟩, -, hz⟩ := hz
  subst hz
  simp only [decide_eq_true_eq] at hflag hmem ⊢
  exact find?_tableDecrypt_eq_of_mem pk sk g m s.2 hflag hmem

lemma hashedG2Run_le_guess [Fintype M] (adv : IND_CCA_Adversary (uKEM pke prf)) :
    Pr{let b ← hashedG2Run (pke := pke) (prf := prf) adv}[b = true] ≤
      Pr{let z ← hashedG2Trace (pke := pke) (prf := prf) adv}[z.2.2.2 = some z.1] := by
  unfold hashedG2Run
  rw [prEvent_map]
  refine prEvent_mono_of_support _ _ _ fun z hz hp => ?_
  simp only [decide_eq_true_eq] at hp
  exact hashedG2Trace_support adv z hz hp.2 hp.1

/-! ## Identification with the OW-PCVA advantage -/

/-- Monotonicity of a two-step event whose predicate also reads the first draw. -/
lemma prEvent_bind_mono_dep {α β γ : Type} (mx : ProbComp α) (f : α → ProbComp β)
    (g : α → ProbComp γ) (p : α → β → Prop) (q : α → γ → Prop)
    (h : ∀ x, Pr{let y ← f x}[p x y] ≤ Pr{let z ← g x}[q x z]) :
    Pr{let x ← mx; let y ← f x}[p x y] ≤ Pr{let x ← mx; let z ← g x}[q x z] := by
  have key := prEvent_bind_mono_of_forall_le (m := ProbComp) mx
    (fun x => do let y ← f x; return p x y) (fun x => do let z ← g x; return q x z) id id
    (fun x => by simpa only [prEvent_norm, bind_assoc, pure_bind, id] using h x)
  simpa only [prEvent_norm, bind_assoc, pure_bind, id] using key

/-- The G2 guess probability is at most the probability that the real game of `owPcaReduction`
(in the lazy random oracle model) returns the challenge. An inequality, because `realRun` also
succeeds on the uniform fallback when the reduction's `findM?` fails. -/
lemma hashedG2Trace_guess_le_realRun [Fintype M] (adv : IND_CCA_Adversary (uKEM pke prf)) :
    Pr{let z ← hashedG2Trace (pke := pke) (prf := prf) adv}[z.2.2.2 = some z.1] ≤
      Pr{let ks ← pke.keygen; let msg ← $ᵗ M;
          let z ← TTransform.realRun pke (owPcaReduction (pke := pke) (prf := prf) adv) ks msg}[
          z = msg] := by
  rw [realRun_guess_eq_realTableRun]
  unfold hashedG2Trace
  calc _ = Pr{let b ← (do
                let ks ← pke.keygen
                let msg ← $ᵗ M
                let g ← $ᵗ (M → R)
                (fun x => decide (x = some msg)) <$>
                  g2Guess adv ks.1 ks.2 g (pke.encrypt ks.1 msg (g msg)))}[b = true] := by
        simp [g2Guess, g2Exp, prEvent_norm]
    _ ≤ Pr{let b ← (do
                let ks ← pke.keygen
                let msg ← $ᵗ M
                let g ← $ᵗ (M → R)
                (fun z => decide (Prod.fst z = msg)) <$>
                  TTransform.realTableRun pke (owPcaReduction adv) g ks msg)}[b = true] := by
        refine prEvent_bind_mono_of_forall_le (m := ProbComp) pke.keygen _ _ _ _ fun ks => ?_
        refine prEvent_bind_mono_of_forall_le (m := ProbComp) ($ᵗ M) _ _ _ _ fun msg => ?_
        refine prEvent_bind_mono_of_forall_le (m := ProbComp) ($ᵗ (M → R)) _ _ _ _ fun g => ?_
        simpa [prEvent_norm] using prEvent_g2Guess_le adv ks g msg
    _ = _ := by simp [prEvent_norm]

/-- The G2 guess probability is at most the OW-PCVA advantage of `owPcaReduction`. -/
lemma hashedG2Trace_guess_le_OW [Fintype M] (adv : IND_CCA_Adversary (uKEM pke prf)) :
    Pr{let z ← hashedG2Trace (pke := pke) (prf := prf) adv}[z.2.2.2 = some z.1] ≤
      OW_PCVA_Advantage TTransform.runtime
        (owPcaReduction (pke := pke) (prf := prf) adv) := by
  rw [TTransform.OW_PCVA_Advantage_eq_realRun]
  exact hashedG2Trace_guess_le_realRun adv

end FujisakiOkamoto.UTransformSecurity

end
