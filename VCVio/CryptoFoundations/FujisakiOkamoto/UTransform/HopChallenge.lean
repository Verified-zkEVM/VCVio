/-
Copyright (c) 2026 Skas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skas
-/

module

public import VCVio.CryptoFoundations.FujisakiOkamoto.UTransform.QueryBound
public import VCVio.CryptoFoundations.FujisakiOkamoto.UTransform.LazyGames
public import VCVio.CryptoFoundations.FujisakiOkamoto.UTransform.HopSimulation
public import VCVio.CryptoFoundations.FujisakiOkamoto.UTransform.HashedCoupling

/-!
# Joint hop from game G1 to game G3 for the implicit-rejection U-transform

Game G1 (`fallbackLazyBias`) and game G3 (`freshKeyBias`) are coupled until the joint bad event
of `jointRun` (`measureETVDist_jointRun_freshKeyRun`). This file bounds that event and assembles
the hop `hop_joint`:

* the touched event costs `(qH₁ + qH₂ + qD₁ + qD₂ + 1) * δ` (`prEvent_jointRun_touched_le`);
* a valid decapsulation that returns the key of the challenge message, which only a pre-challenge
  query can do, costs `qD₁ / |M|` (`prEvent_jointRun_decapsed_le`);
* a key query at the challenge message, with no touched failure, is paid by the OW-PCVA advantage
  of `owPcaReduction` (`prEvent_jointRun_hashed_le`).

In game G3 the challenge key is independent of the hidden bit, so its bias is zero
(`freshKeyBias_eq_zero`).
-/

public section

open OracleComp OracleSpec ENNReal
open KEMScheme PRFScheme
open OracleComp.ProgramLogic.Relational

namespace FujisakiOkamoto.UTransformSecurity

variable {M PK SK R C KPRF K : Type}
  {pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C} {prf : PRFScheme KPRF C K}

/-- The logged lazy state of the challenge hop: the lazy caches of `LazyCaches`, the challenge
ciphertext once drawn, and the ciphertexts read through the lazy table `T`, most recent first. The
challenge read itself is not logged. -/
abbrev LogState (M R K C : Type) :=
  LazyCaches M R K C × Option C × List C

/-- Lift a computation on the lazy caches to the logged state, leaving the log unchanged. -/
@[expose]
noncomputable def logLift {α : Type} (x : StateT (LazyCaches M R K C) ProbComp α) :
    StateT (LogState M R K C) ProbComp α := fun s => do
  let (a, cs) ← x s.1
  pure (a, (cs, s.2.1, s.2.2))

/-- Lazy read of `T` at `c`, logging `c`. -/
@[expose]
noncomputable def logCt [DecidableEq M] [DecidableEq C] [SampleableType R] [SampleableType K]
    (c : C) : StateT (LogState M R K C) ProbComp K := fun s => do
  let (k, cs) ← (lazyCt c).run s.1
  pure (k, (cs, s.2.1, c :: s.2.2))

/-- The challenge key read of `T` at `c`: it records `c` as the challenge ciphertext, without
logging the read. -/
@[expose]
noncomputable def chalCt [DecidableEq M] [DecidableEq C] [SampleableType R] [SampleableType K]
    (c : C) : StateT (LogState M R K C) ProbComp K := fun s => do
  let (k, cs) ← (lazyCt c).run s.1
  pure (k, (cs, some c, s.2.2))

/-- The fresh challenge key of game G3: a uniform key, with `c` recorded as the challenge
ciphertext and the lazy caches untouched. -/
@[expose]
noncomputable def freshChal [SampleableType K]
    (c : C) : StateT (LogState M R K C) ProbComp K := fun s => do
  let k ← ($ᵗ K : ProbComp K)
  pure (k, (s.1, some c, s.2.2))

/-- The challenge is touched: the challenge ciphertext was read through the log. -/
@[expose]
def logBad [DecidableEq C] (s : LogState M R K C) : Bool :=
  match s.2.1 with
  | none => false
  | some c => decide (c ∈ s.2.2)

/-- Game G2 with the read log: the `simulatedBias` game on the lazy caches, returning the challenge
bit together with `logBad`. -/
@[expose]
noncomputable def g2BadRun
    [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K]
    (adv : IND_CCA_Adversary (uKEM pke prf)) :
    ProbComp (Bool × Bool) := do
  let (pk, _) ← pke.keygen
  let (b, s) ← (ccaExp (m := StateT (LogState M R K C) ProbComp) pk
      (fun msg => logLift (lazyCoin msg))
      (fun msg => do
        let r ← logLift (lazyCoin msg)
        logCt (pke.encrypt pk msg r))
      (fun c => some <$> logCt c)
      (encChalM pke pk (fun msg => logLift (lazyCoin msg)) fun _ c => chalCt c) adv).run
      ((∅, ∅, ∅), none, [])
  pure (b, logBad s)

/-- Game G3 with the read log: as `g2BadRun`, with a fresh uniform challenge key. -/
@[expose]
noncomputable def g3BadRun
    [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K]
    (adv : IND_CCA_Adversary (uKEM pke prf)) :
    ProbComp (Bool × Bool) := do
  let (pk, _) ← pke.keygen
  let (b, s) ← (ccaExp (m := StateT (LogState M R K C) ProbComp) pk
      (fun msg => logLift (lazyCoin msg))
      (fun msg => do
        let r ← logLift (lazyCoin msg)
        logCt (pke.encrypt pk msg r))
      (fun c => some <$> logCt c)
      (encChalM pke pk (fun msg => logLift (lazyCoin msg)) fun _ c => freshChal c) adv).run
      ((∅, ∅, ∅), none, [])
  pure (b, logBad s)

/-- Game G2 (`simulatedBias`) as a Boolean-valued computation on the lazy caches. -/
@[expose]
noncomputable def chalSimRun
    [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K]
    (adv : IND_CCA_Adversary (uKEM pke prf)) :
    ProbComp Bool :=
  (fun z : Bool × Bool => z.1) <$> g2BadRun adv

/-- Game G3 (`freshKeyBias`) as a Boolean-valued computation on the lazy caches. -/
@[expose]
noncomputable def chalFreshRun
    [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K]
    (adv : IND_CCA_Adversary (uKEM pke prf)) :
    ProbComp Bool :=
  (fun z : Bool × Bool => z.1) <$> g3BadRun adv

/-! ### Projection helpers: the logged game projects onto the lazy game -/

private lemma proj_map_map {α γ δ : Type} (A : ProbComp α) (f : α → γ) (g : α → δ)
    (Q : γ → δ → Prop) (hQ : ∀ a, Q (f a) (g a)) : RelTriple (f <$> A) (g <$> A) Q := by
  have h : RelTriple A A (fun a b => Q (f a) (g b)) :=
    relTriple_post_mono (relTriple_refl A) fun a b hab => by
      obtain rfl : a = b := hab
      exact hQ a
  exact relTriple_map h

private lemma proj_self_map {α β : Type} (A : ProbComp α) (g : α → β) (Q : α → β → Prop)
    (hQ : ∀ a, Q a (g a)) : RelTriple A (g <$> A) Q := by
  simpa only [id_map] using proj_map_map A id g Q hQ

private lemma lift_run {α σ : Type} (A : ProbComp α) (u : σ) :
    (monadLift A : StateT σ ProbComp α).run u = (fun a => (a, u)) <$> A := by
  simp only [StateT.run, map_eq_bind_pure_comp]
  rfl

private lemma logLift_run {α : Type} (x : StateT (LazyCaches M R K C) ProbComp α)
    (s : LogState M R K C) :
    (logLift x).run s =
      (fun p : α × LazyCaches M R K C => (p.1, (p.2, s.2.1, s.2.2))) <$> x.run s.1 := by
  simp only [logLift, StateT.run, map_eq_bind_pure_comp]
  rfl

private lemma logCt_run [DecidableEq M] [DecidableEq C] [SampleableType R] [SampleableType K]
    (c : C) (s : LogState M R K C) :
    (logCt c : StateT (LogState M R K C) ProbComp K).run s =
      (fun p : K × LazyCaches M R K C => (p.1, (p.2, s.2.1, c :: s.2.2))) <$>
        (lazyCt c).run s.1 := by
  simp only [logCt, StateT.run, map_eq_bind_pure_comp]
  rfl

private lemma chalCt_run [DecidableEq M] [DecidableEq C] [SampleableType R] [SampleableType K]
    (c : C) (s : LogState M R K C) :
    (chalCt c : StateT (LogState M R K C) ProbComp K).run s =
      (fun p : K × LazyCaches M R K C => (p.1, (p.2, some c, s.2.2))) <$>
        (lazyCt c).run s.1 := by
  simp only [chalCt, StateT.run, map_eq_bind_pure_comp]
  rfl

private lemma freshChal_run [SampleableType K] (c : C) (s : LogState M R K C) :
    (freshChal c : StateT (LogState M R K C) ProbComp K).run s =
      (fun k : K => (k, (s.1, some c, s.2.2))) <$> ($ᵗ K : ProbComp K) := by
  simp only [freshChal, StateT.run, map_eq_bind_pure_comp]
  rfl

private lemma proj_logLift_rel {α : Type} (x : StateT (LazyCaches M R K C) ProbComp α)
    (u : LazyCaches M R K C) (s : LogState M R K C) (hs : s.1 = u) :
    RelTriple (x.run u) ((logLift x).run s) (fun p₁ p₂ => p₁.1 = p₂.1 ∧ p₂.2.1 = p₁.2) := by
  rw [logLift_run, hs]
  exact proj_self_map _ _ _ fun _ => ⟨rfl, rfl⟩

private lemma proj_logCt_rel [DecidableEq M] [DecidableEq C] [SampleableType R] [SampleableType K]
    (c : C) (u : LazyCaches M R K C) (s : LogState M R K C)
    (hs : s.1 = u) :
    RelTriple ((lazyCt c).run u) ((logCt c : StateT (LogState M R K C) ProbComp K).run s)
      (fun p₁ p₂ => p₁.1 = p₂.1 ∧ p₂.2.1 = p₁.2) := by
  rw [logCt_run, hs]
  exact proj_self_map _ _ _ fun _ => ⟨rfl, rfl⟩

private lemma proj_chalCt_rel [DecidableEq M] [DecidableEq C] [SampleableType R] [SampleableType K]
    (c : C) (u : LazyCaches M R K C) (s : LogState M R K C)
    (hs : s.1 = u) :
    RelTriple ((lazyCt c).run u) ((chalCt c : StateT (LogState M R K C) ProbComp K).run s)
      (fun p₁ p₂ => p₁.1 = p₂.1 ∧ p₂.2.1 = p₁.2) := by
  rw [chalCt_run, hs]
  exact proj_self_map _ _ _ fun _ => ⟨rfl, rfl⟩

private lemma proj_liftM_rel {α : Type} (A : ProbComp α) (u : LazyCaches M R K C)
    (s : LogState M R K C) (hs : s.1 = u) :
    RelTriple ((monadLift A : StateT (LazyCaches M R K C) ProbComp α).run u)
      ((monadLift A : StateT (LogState M R K C) ProbComp α).run s)
      (fun p₁ p₂ => p₁.1 = p₂.1 ∧ p₂.2.1 = p₁.2) := by
  rw [lift_run, lift_run]
  exact proj_map_map A _ _ _ fun _ => ⟨rfl, hs⟩

private lemma proj_fresh_rel [SampleableType K]
    (c : C) (u : LazyCaches M R K C) (s : LogState M R K C)
    (hs : s.1 = u) :
    RelTriple ((monadLift ($ᵗ K : ProbComp K) : StateT (LazyCaches M R K C) ProbComp K).run u)
      ((freshChal c : StateT (LogState M R K C) ProbComp K).run s)
      (fun p₁ p₂ => p₁.1 = p₂.1 ∧ p₂.2.1 = p₁.2) := by
  rw [lift_run, freshChal_run]
  exact proj_map_map _ _ _ _ fun _ => ⟨rfl, hs⟩

private lemma proj_key_rel [DecidableEq M] [DecidableEq C] [SampleableType R] [SampleableType K]
    (pk : PK) (msg : M) (u : LazyCaches M R K C)
    (s : LogState M R K C) (hs : s.1 = u) :
    RelTriple
      ((do let r ← lazyCoin msg; lazyCt (pke.encrypt pk msg r) :
        StateT (LazyCaches M R K C) ProbComp K).run u)
      ((do let r ← logLift (lazyCoin msg); logCt (pke.encrypt pk msg r) :
        StateT (LogState M R K C) ProbComp K).run s)
      (fun p₁ p₂ => p₁.1 = p₂.1 ∧ p₂.2.1 = p₁.2) := by
  rw [StateT.run_bind, StateT.run_bind]
  refine relTriple_bind (proj_logLift_rel (lazyCoin msg) u s hs) ?_
  rintro ⟨r, u'⟩ ⟨r', s'⟩ ⟨hr, hsu⟩
  subst hr
  exact proj_logCt_rel (pke.encrypt pk msg r) u' s' hsu

private lemma proj_ccaHandler_rel
    [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K]
    (coinL : M → StateT (LazyCaches M R K C) ProbComp R)
    (hkL : M → StateT (LazyCaches M R K C) ProbComp K)
    (decL : C → StateT (LazyCaches M R K C) ProbComp (Option K))
    (coinG : M → StateT (LogState M R K C) ProbComp R)
    (hkG : M → StateT (LogState M R K C) ProbComp K)
    (decG : C → StateT (LogState M R K C) ProbComp (Option K))
    (hcoin : ∀ (msg : M) (u : LazyCaches M R K C) (s : LogState M R K C), s.1 = u →
      RelTriple ((coinL msg).run u) ((coinG msg).run s) (fun p₁ p₂ => p₁.1 = p₂.1 ∧ p₂.2.1 = p₁.2))
    (hkey : ∀ (msg : M) (u : LazyCaches M R K C) (s : LogState M R K C), s.1 = u →
      RelTriple ((hkL msg).run u) ((hkG msg).run s) (fun p₁ p₂ => p₁.1 = p₂.1 ∧ p₂.2.1 = p₁.2))
    (hdec : ∀ (c : C) (u : LazyCaches M R K C) (s : LogState M R K C), s.1 = u →
      RelTriple ((decL c).run u) ((decG c).run s) (fun p₁ p₂ => p₁.1 = p₂.1 ∧ p₂.2.1 = p₁.2))
    (t : (IND_CCA_oracleSpec (uKEM pke prf)).Domain) (u : LazyCaches M R K C)
    (s : LogState M R K C) (hs : s.1 = u) :
    RelTriple ((ccaHandler (pke := pke) (prf := prf) coinL hkL decL t).run u)
      ((ccaHandler (pke := pke) (prf := prf) coinG hkG decG t).run s)
      (fun p₁ p₂ => p₁.1 = p₂.1 ∧ p₂.2.1 = p₁.2) := by
  rcases t with (n | m | m) | c
  · exact proj_liftM_rel (unifSpec.query n) u s hs
  · exact hcoin m u s hs
  · exact hkey m u s hs
  · exact hdec c u s hs

private lemma proj_ite_rel [DecidableEq C] (c₁ : C)
    (decL : C → StateT (LazyCaches M R K C) ProbComp (Option K))
    (decG : C → StateT (LogState M R K C) ProbComp (Option K))
    (hdec : ∀ (c : C) (u : LazyCaches M R K C) (s : LogState M R K C), s.1 = u →
      RelTriple ((decL c).run u) ((decG c).run s) (fun p₁ p₂ => p₁.1 = p₂.1 ∧ p₂.2.1 = p₁.2))
    (c : C) (u : LazyCaches M R K C) (s : LogState M R K C) (hs : s.1 = u) :
    RelTriple
      ((if c = c₁ then pure none else decL c :
        StateT (LazyCaches M R K C) ProbComp (Option K)).run u)
      ((if c = c₁ then pure none else decG c : StateT (LogState M R K C) ProbComp (Option K)).run s)
      (fun p₁ p₂ => p₁.1 = p₂.1 ∧ p₂.2.1 = p₁.2) := by
  by_cases h : c = c₁
  · simp only [h, ↓reduceIte, StateT.run_pure]
    exact relTriple_pure_pure ⟨rfl, hs⟩
  · simp only [h, ↓reduceIte]
    exact hdec c u s hs

private lemma proj_ccaExp_rel
    [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K]
    (pk : PK)
    (coinL : M → StateT (LazyCaches M R K C) ProbComp R)
    (hkL : M → StateT (LazyCaches M R K C) ProbComp K)
    (decL : C → StateT (LazyCaches M R K C) ProbComp (Option K))
    (chalL : StateT (LazyCaches M R K C) ProbComp (C × K))
    (coinG : M → StateT (LogState M R K C) ProbComp R)
    (hkG : M → StateT (LogState M R K C) ProbComp K)
    (decG : C → StateT (LogState M R K C) ProbComp (Option K))
    (chalG : StateT (LogState M R K C) ProbComp (C × K))
    (hcoin : ∀ (msg : M) (u : LazyCaches M R K C) (s : LogState M R K C), s.1 = u →
      RelTriple ((coinL msg).run u) ((coinG msg).run s) (fun p₁ p₂ => p₁.1 = p₂.1 ∧ p₂.2.1 = p₁.2))
    (hkey : ∀ (msg : M) (u : LazyCaches M R K C) (s : LogState M R K C), s.1 = u →
      RelTriple ((hkL msg).run u) ((hkG msg).run s) (fun p₁ p₂ => p₁.1 = p₂.1 ∧ p₂.2.1 = p₁.2))
    (hdec : ∀ (c : C) (u : LazyCaches M R K C) (s : LogState M R K C), s.1 = u →
      RelTriple ((decL c).run u) ((decG c).run s) (fun p₁ p₂ => p₁.1 = p₂.1 ∧ p₂.2.1 = p₁.2))
    (hchal : ∀ (u : LazyCaches M R K C) (s : LogState M R K C), s.1 = u →
      RelTriple (chalL.run u) (chalG.run s) (fun p₁ p₂ => p₁.1 = p₂.1 ∧ p₂.2.1 = p₁.2))
    (adv : IND_CCA_Adversary (uKEM pke prf)) (u : LazyCaches M R K C)
    (s : LogState M R K C) (hs : s.1 = u) :
    RelTriple
      ((ccaExp (m := StateT (LazyCaches M R K C) ProbComp) pk coinL hkL decL chalL adv).run u)
      ((ccaExp (m := StateT (LogState M R K C) ProbComp) pk coinG hkG decG chalG adv).run s)
      (fun p₁ p₂ => p₁.1 = p₂.1 ∧ p₂.2.1 = p₁.2) := by
  simp only [ccaExp, StateT.run_bind]
  refine relTriple_bind
    (relTriple_simulateQ_run (ccaHandler (pke := pke) (prf := prf) coinL hkL decL)
      (ccaHandler (pke := pke) (prf := prf) coinG hkG decG) (fun u' s' => s'.1 = u')
      (adv.preChallenge pk)
      (fun t u₁ s₁ h => proj_ccaHandler_rel coinL hkL decL coinG hkG decG hcoin hkey hdec t u₁ s₁ h)
      u s hs) ?_
  rintro ⟨st₁, u₁⟩ ⟨st₂, s₁⟩ ⟨hst, hsu⟩
  subst hst
  refine relTriple_bind (proj_liftM_rel ($ᵗ Bool : ProbComp Bool) u₁ s₁ hsu) ?_
  rintro ⟨b₁, u₂⟩ ⟨b₂, s₂⟩ ⟨hb, hsu₂⟩
  subst hb
  refine relTriple_bind (hchal u₂ s₂ hsu₂) ?_
  rintro ⟨⟨c₁, k₁⟩, u₃⟩ ⟨⟨c₂, k₂⟩, s₃⟩ ⟨hck, hsu₃⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hck
  refine relTriple_bind (proj_liftM_rel ($ᵗ K : ProbComp K) u₃ s₃ hsu₃) ?_
  rintro ⟨kr₁, u₄⟩ ⟨kr₂, s₄⟩ ⟨hkr, hsu₄⟩
  subst hkr
  refine relTriple_bind
    (relTriple_simulateQ_run
      (ccaHandler (pke := pke) (prf := prf) coinL hkL fun c => if c = c₁ then pure none else decL c)
      (ccaHandler (pke := pke) (prf := prf) coinG hkG fun c => if c = c₁ then pure none else decG c)
      (fun u' s' => s'.1 = u')
      (adv.postChallenge st₁ c₁ (if b₁ then k₁ else kr₁))
      (fun t u₅ s₅ h =>
        proj_ccaHandler_rel coinL hkL _ coinG hkG _ hcoin hkey (proj_ite_rel c₁ decL decG hdec)
          t u₅ s₅ h)
      u₄ s₄ hsu₄) ?_
  rintro ⟨bb₁, u₆⟩ ⟨bb₂, s₆⟩ ⟨hbb, hsu₆⟩
  subst hbb
  simp only [StateT.run_pure]
  exact relTriple_pure_pure ⟨rfl, hsu₆⟩

private lemma proj_encChalM_rel [SampleableType M] (pk : PK)
    (coinL : M → StateT (LazyCaches M R K C) ProbComp R)
    (chalL : M → C → StateT (LazyCaches M R K C) ProbComp K)
    (coinG : M → StateT (LogState M R K C) ProbComp R)
    (chalG : M → C → StateT (LogState M R K C) ProbComp K)
    (hcoin : ∀ (msg : M) (u : LazyCaches M R K C) (s : LogState M R K C), s.1 = u →
      RelTriple ((coinL msg).run u) ((coinG msg).run s) (fun p₁ p₂ => p₁.1 = p₂.1 ∧ p₂.2.1 = p₁.2))
    (hkey : ∀ (msg : M) (c : C) (u : LazyCaches M R K C) (s : LogState M R K C), s.1 = u →
      RelTriple ((chalL msg c).run u) ((chalG msg c).run s)
        (fun p₁ p₂ => p₁.1 = p₂.1 ∧ p₂.2.1 = p₁.2))
    (u : LazyCaches M R K C) (s : LogState M R K C) (hs : s.1 = u) :
    RelTriple ((encChalM pke pk coinL chalL).run u) ((encChalM pke pk coinG chalG).run s)
      (fun p₁ p₂ => p₁.1 = p₂.1 ∧ p₂.2.1 = p₁.2) := by
  simp only [encChalM, StateT.run_bind]
  refine relTriple_bind (proj_liftM_rel ($ᵗ M : ProbComp M) u s hs) ?_
  rintro ⟨msg₁, u₁⟩ ⟨msg₂, s₁⟩ ⟨hm, hsu₁⟩
  subst hm
  refine relTriple_bind (hcoin msg₁ u₁ s₁ hsu₁) ?_
  rintro ⟨r₁, u₂⟩ ⟨r₂, s₂⟩ ⟨hr, hsu₂⟩
  subst hr
  refine relTriple_bind (hkey msg₁ (pke.encrypt pk msg₁ r₁) u₂ s₂ hsu₂) ?_
  rintro ⟨k₁, u₃⟩ ⟨k₂, s₃⟩ ⟨hk, hsu₃⟩
  subst hk
  simp only [StateT.run_pure]
  exact relTriple_pure_pure ⟨rfl, hsu₃⟩

private lemma proj_some_rel [DecidableEq M] [DecidableEq C] [SampleableType R] [SampleableType K]
    (c : C) (u : LazyCaches M R K C) (s : LogState M R K C)
    (hs : s.1 = u) :
    RelTriple ((some <$> lazyCt c : StateT (LazyCaches M R K C) ProbComp (Option K)).run u)
      ((some <$> logCt c : StateT (LogState M R K C) ProbComp (Option K)).run s)
      (fun p₁ p₂ => p₁.1 = p₂.1 ∧ p₂.2.1 = p₁.2) := by
  rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp, StateT.run_bind, StateT.run_bind]
  refine relTriple_bind (proj_logCt_rel c u s hs) ?_
  rintro ⟨k₁, u'⟩ ⟨k₂, s'⟩ ⟨hk, hsu⟩
  subst hk
  simp only [Function.comp_apply, StateT.run_pure]
  exact relTriple_pure_pure ⟨rfl, hsu⟩

private lemma map_fst_eq_bind (x : ProbComp (Bool × LazyCaches M R K C)) :
    (fun p => p.1) <$> x = x >>= fun p => pure p.1 := by
  simp only [map_eq_bind_pure_comp]
  rfl

/-- The lazy G2 game has the bias of `chalSimRun`: the read log does not change the bit. -/
theorem lazyG2Bias_eq_chalSimRun
    [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K]
    (adv : IND_CCA_Adversary (uKEM pke prf)) :
    lazyG2Bias adv = (𝒟[chalSimRun adv]).boolBias := by
  unfold lazyG2Bias chalSimRun g2BadRun
  congr 1
  refine evalDist_eq_of_relTriple_eqRel ?_
  rw [map_bind]
  refine relTriple_bind (relTriple_refl pke.keygen) ?_
  rintro ⟨pk, sk⟩ _ rfl
  dsimp only
  rw [StateT.run', map_fst_eq_bind, map_bind]
  refine relTriple_bind
    (proj_ccaExp_rel pk (fun msg => lazyCoin msg)
      (fun msg => do let r ← lazyCoin msg; lazyCt (pke.encrypt pk msg r))
      (fun c => some <$> lazyCt c)
      (encChalM pke pk lazyCoin fun _ c => lazyCt c)
      (fun msg => logLift (lazyCoin msg))
      (fun msg => do let r ← logLift (lazyCoin msg); logCt (pke.encrypt pk msg r))
      (fun c => some <$> logCt c)
      (encChalM pke pk (fun msg => logLift (lazyCoin msg)) fun _ c => chalCt c)
      (fun msg u s hs => proj_logLift_rel (lazyCoin msg) u s hs)
      (fun msg u s hs => proj_key_rel pk msg u s hs)
      (fun c u s hs => proj_some_rel c u s hs)
      (fun u s hs => proj_encChalM_rel pk lazyCoin (fun _ c => lazyCt c)
        (fun msg => logLift (lazyCoin msg)) (fun _ c => chalCt c)
        (fun msg u s hs => proj_logLift_rel (lazyCoin msg) u s hs)
        (fun msg c u s hs => proj_chalCt_rel c u s hs) u s hs)
      adv ((∅, ∅, ∅) : LazyCaches M R K C) (((∅, ∅, ∅), none, []) : LogState M R K C) rfl)
    ?_
  rintro ⟨b₁, u₁⟩ ⟨b₂, s₂⟩ ⟨hb, -⟩
  subst hb
  simp only [map_pure]
  exact relTriple_pure_pure rfl

/-- The lazy G3 game has the bias of `chalFreshRun`: the read log does not change the bit. -/
theorem lazyG3Bias_eq_chalFreshRun
    [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K]
    (adv : IND_CCA_Adversary (uKEM pke prf)) :
    lazyG3Bias adv = (𝒟[chalFreshRun adv]).boolBias := by
  unfold lazyG3Bias chalFreshRun g3BadRun
  congr 1
  refine evalDist_eq_of_relTriple_eqRel ?_
  rw [map_bind]
  refine relTriple_bind (relTriple_refl pke.keygen) ?_
  rintro ⟨pk, sk⟩ _ rfl
  dsimp only
  rw [StateT.run', map_fst_eq_bind, map_bind]
  refine relTriple_bind
    (proj_ccaExp_rel pk (fun msg => lazyCoin msg)
      (fun msg => do let r ← lazyCoin msg; lazyCt (pke.encrypt pk msg r))
      (fun c => some <$> lazyCt c)
      (encChalM pke pk lazyCoin fun _ _ => liftM ($ᵗ K : ProbComp K))
      (fun msg => logLift (lazyCoin msg))
      (fun msg => do let r ← logLift (lazyCoin msg); logCt (pke.encrypt pk msg r))
      (fun c => some <$> logCt c)
      (encChalM pke pk (fun msg => logLift (lazyCoin msg)) fun _ c => freshChal c)
      (fun msg u s hs => proj_logLift_rel (lazyCoin msg) u s hs)
      (fun msg u s hs => proj_key_rel pk msg u s hs)
      (fun c u s hs => proj_some_rel c u s hs)
      (fun u s hs => proj_encChalM_rel pk lazyCoin (fun _ _ => liftM ($ᵗ K : ProbComp K))
        (fun msg => logLift (lazyCoin msg)) (fun _ c => freshChal c)
        (fun msg u s hs => proj_logLift_rel (lazyCoin msg) u s hs)
        (fun msg c u s hs => proj_fresh_rel c u s hs) u s hs)
      adv ((∅, ∅, ∅) : LazyCaches M R K C) (((∅, ∅, ∅), none, []) : LogState M R K C) rfl)
    ?_
  rintro ⟨b₁, u₁⟩ ⟨b₂, s₂⟩ ⟨hb, -⟩
  subst hb
  simp only [map_pure]
  exact relTriple_pure_pure rfl

/-! ## The joint bad event -/

lemma jointRun_eq
    [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K]
    [Fintype M] (adv : IND_CCA_Adversary (uKEM pke prf)) :
    jointRun adv = (do
      let g ← $ᵗ (M → R)
      let (pk, sk) ← pke.keygen
      let (b, s) ← (ccaExp (m := StateT (JointState M K C) ProbComp) pk (jCoin g) jKey
        (jDec pke pk sk g) (encChal pke pk g jointChalKey) adv).run ((∅, ∅), JointLog.empty)
      pure (b, jointFlags pke pk sk g s.2)) := rfl

lemma jointKeyRead_log [DecidableEq M] [SampleableType K]
    {msg : M} {s : JointState M K C} {z : K × JointState M K C}
    (hz : z ∈ support ((jointKeyRead msg : StateT (JointState M K C) ProbComp K).run s)) :
    z.2.2 = s.2 := by
  simp only [jointKeyRead, StateT.run, mem_support_bind_iff] at hz
  obtain ⟨⟨k, hc⟩, -, hz⟩ := hz
  simp only [support_pure, Set.mem_singleton_iff] at hz
  rw [hz]

lemma jointFallback_log [DecidableEq C] [SampleableType K]
    {c : C} {s : JointState M K C} {z : K × JointState M K C}
    (hz : z ∈ support ((jointFallback c : StateT (JointState M K C) ProbComp K).run s)) :
    z.2.2 = s.2 := by
  simp only [jointFallback, StateT.run, mem_support_bind_iff] at hz
  obtain ⟨⟨k, hc⟩, -, hz⟩ := hz
  simp only [support_pure, Set.mem_singleton_iff] at hz
  rw [hz]

lemma liftM_run_joint {α : Type} (A : ProbComp α) (u : JointState M K C) :
    (liftM A : StateT (JointState M K C) ProbComp α).run u = A >>= fun a => pure (a, u) := rfl

lemma jointChalKey_log [DecidableEq M] [SampleableType K]
    {msg : M} {c : C} {s : JointState M K C} {z : K × JointState M K C}
    (hz : z ∈ support ((jointChalKey msg c : StateT (JointState M K C) ProbComp K).run s)) :
    z.2.2 = { s.2 with touched := msg :: s.2.touched, chal := some msg } := by
  simp only [jointChalKey, seqRight_eq_bind, StateT.run_bind, jointLog_run, pure_bind] at hz
  exact jointKeyRead_log hz

/-- A coin, key or uniform query of `jointRun` leaves the challenge and the decapsulation log
unchanged; a decapsulation query is a step of its handler. -/
lemma joint_handler_step
    [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K]
    (g : M → R) (d : C → StateT (JointState M K C) ProbComp (Option K))
    (P : JointState M K C → JointState M K C → Prop)
    (hd : ∀ c s, ∀ z ∈ support ((d c).run s), P s z.2)
    (t : (IND_CCA_oracleSpec (uKEM pke prf)).Domain) (s : JointState M K C)
    (z : (IND_CCA_oracleSpec (uKEM pke prf)).Range t × JointState M K C)
    (hz : z ∈ support ((ccaHandler (pke := pke) (prf := prf) (jCoin g) jKey d t).run s)) :
    (z.2.2.chal = s.2.chal ∧ z.2.2.decapsed = s.2.decapsed) ∨
      ((∃ c, t = .inr c) ∧ P s z.2) := by
  rcases t with (n | m | m) | c
  · left
    have h : ∀ (A : ProbComp (unifSpec.Range n)), ∀ y ∈ support ((liftM A :
        StateT (JointState M K C) ProbComp (unifSpec.Range n)).run s), y.2 = s := by
      intro A y hy
      rw [liftM_run_joint] at hy
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hy
      obtain ⟨a, -, rfl⟩ := hy
      rfl
    rw [h _ z hz]
    exact ⟨rfl, rfl⟩
  · left
    change z ∈ support ((jCoin g m).run s) at hz
    simp only [jCoin, seqRight_eq_bind, StateT.run_bind, jointLog_run, pure_bind,
      StateT.run_pure, support_pure] at hz
    subst hz
    exact ⟨rfl, rfl⟩
  · left
    change z ∈ support ((jKey m).run s) at hz
    simp only [jKey, seqRight_eq_bind, StateT.run_bind, jointLog_run, pure_bind] at hz
    rw [jointKeyRead_log hz]
    exact ⟨rfl, rfl⟩
  · exact Or.inr ⟨⟨c, rfl⟩, hd c s z hz⟩

/-- A decapsulation query of `jointRun` leaves the challenge unchanged and logs at most one
message, which re-encrypts to the queried ciphertext. -/
lemma jointDec_step [DecidableEq M] [DecidableEq C] [SampleableType K]
    (g : M → R) (pk : PK) (sk : SK) (c : C) (s : JointState M K C)
    (z : Option K × JointState M K C)
    (hz : z ∈ support ((jDec pke pk sk g c).run s)) :
    z.2.2.chal = s.2.chal ∧ (z.2.2.decapsed = s.2.decapsed ∨
      ∃ x, pke.decrypt sk c = some x ∧ pke.encrypt pk x (g x) = c ∧
        z.2.2.decapsed = x :: s.2.decapsed) := by
  unfold jDec jointTouchDec decapsOf at hz
  rcases hdec : pke.decrypt sk c with _ | x
  · simp only [hdec, seqRight_eq_bind, pure_bind, StateT.run_map, support_map, Set.mem_image] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    rw [jointFallback_log hw]
    exact ⟨rfl, Or.inl rfl⟩
  · by_cases henc : pke.encrypt pk x (g x) = c
    · simp only [hdec, henc, ↓reduceIte, seqRight_eq_bind, StateT.run_bind, jointLog_run, pure_bind,
        StateT.run_map, support_map, Set.mem_image] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      rw [jointKeyRead_log hw]
      exact ⟨rfl, Or.inr ⟨x, rfl, henc, rfl⟩⟩
    · simp only [hdec, henc, ↓reduceIte, seqRight_eq_bind, StateT.run_bind, jointLog_run, pure_bind,
        StateT.run_map, support_map, Set.mem_image] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      rw [jointFallback_log hw]
      exact ⟨rfl, Or.inl rfl⟩

/-- **Decapsulation of the challenge message.** The probability that a valid decapsulation returns
the key of the challenge message `m*` is at most `qD₁ / |M|`.

Plan. A valid decapsulation of `c` logs `x` with `encrypt pk x (g x) = c`. After the challenge,
`x = m*` would force `c = c*`, which the post-challenge oracle refuses, so only pre-challenge
entries can equal `m*`. The pre-challenge phase logs at most `qD₁` messages (`hq.1`, via the
support of a query-bounded run), and `m*` is drawn uniformly after it, so `m*` is among them with
probability at most `qD₁ / |M|`. -/
theorem prEvent_jointRun_decapsed_le
    [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K]
    [Fintype M] (adv : IND_CCA_Adversary (uKEM pke prf))
    {qH₁ qD₁ qH₂ qD₂ : ℕ} (hq : IND_CCA_MakesAtMostQueries adv qH₁ qD₁ qH₂ qD₂) :
    Pr{let z ← jointRun adv}[z.2.decapsed = true] ≤
      (qD₁ : ℝ≥0∞) / (Fintype.card M : ℝ≥0∞) := by
  rw [jointRun_eq]
  refine prEvent_bind_le_of_forall_le _ _ _ fun g => ?_
  refine prEvent_bind_le_of_forall_le _ _ _ fun ks => ?_
  obtain ⟨pk, sk⟩ := ks
  dsimp only
  simp only [ccaExp, StateT.run_bind, bind_assoc]
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun p hp => ?_
  have hlen : p.2.2.decapsed.length ≤ qD₁ := by
    have h := (hq.1 pk).2.cost_le_of_mem_support_run_simulateQ
      (impl := ccaHandler (pke := pke) (prf := prf) (jCoin g) jKey (jDec pke pk sk g))
      (fun s => s.2.decapsed.length)
      (fun t _ s z hz => by
        rcases joint_handler_step g _ (fun s s' => s'.2.decapsed.length ≤ s.2.decapsed.length + 1)
          (fun c s z hz => by
            rcases (jointDec_step g pk sk c s z hz).2 with h | ⟨x, -, -, h⟩
            · rw [h]; exact Nat.le_succ _
            · rw [h]; exact le_rfl) t s z hz with ⟨-, h⟩ | ⟨-, h⟩
        · rw [h]; exact Nat.le_succ _
        · exact h)
      (fun t ht s z hz => by
        rcases joint_handler_step g _ (fun _ _ => True) (fun _ _ _ _ => trivial) t s z hz with
          ⟨-, h⟩ | ⟨⟨c, rfl⟩, -⟩
        · rw [h]
        · exact absurd rfl ht)
      ((∅, ∅), JointLog.empty) p hp
    simpa [JointLog.empty] using h
  simp only [liftM_run_joint, encChal, StateT.run_bind, bind_assoc, pure_bind, StateT.run_pure]
  refine prEvent_bind_le_of_forall_le _ _ _ fun b => ?_
  refine (prEvent_bind_le_prEvent_of_support _ _ (fun msg => msg ∈ p.2.2.decapsed) _
    fun msg _ hmsg => ?_).trans ((SampleableType.prEvent_uniformSample_mem_le _).trans ?_)
  · refine prEvent_eq_zero_of_forall_mem_support _ _ fun z hz => ?_
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨y₁, hy₁, kr, -, y₃, hy₃, rfl⟩ := hz
    have hinv := simulateQ_run_preserves_inv_of_query _
      (fun s : JointState M K C => s.2.chal = some msg ∧
        (msg ∈ s.2.decapsed → msg ∈ p.2.2.decapsed))
      (fun t s hs z hz => by
        rcases joint_handler_step g _
          (fun s s' => s.2.chal = some msg → (msg ∈ s.2.decapsed → msg ∈ p.2.2.decapsed) →
            s'.2.chal = some msg ∧ (msg ∈ s'.2.decapsed → msg ∈ p.2.2.decapsed))
          (fun c s z hz h₀ h₀' => by
            by_cases hc : c = pke.encrypt pk msg (g msg)
            · simp only [hc, ↓reduceIte, StateT.run_pure, support_pure,
                Set.mem_singleton_iff] at hz
              subst hz
              exact ⟨h₀, h₀'⟩
            · simp only [hc, ↓reduceIte] at hz
              obtain ⟨h₁, h₂⟩ := jointDec_step g pk sk c s z hz
              refine ⟨h₁.trans h₀, ?_⟩
              rcases h₂ with h₂ | ⟨x, -, hx, h₂⟩
              · rw [h₂]; exact h₀'
              · rw [h₂, List.mem_cons]
                rintro (rfl | h)
                · exact absurd hx.symm hc
                · exact h₀' h) t s z hz with ⟨h₁, h₂⟩ | ⟨-, h⟩
        · rw [h₁, h₂]; exact hs
        · exact h hs.1 hs.2)
      _ y₁.2 (by rw [jointChalKey_log hy₁]; exact ⟨rfl, id⟩) y₃ hy₃
    simp only [jointFlags, hinv.1, decide_eq_true_eq]
    exact fun h => hmsg (hinv.2 h)
  · gcongr

/-- **Key query at the challenge message.** The probability that no touched message fails and the
challenge message `m*` is queried to the key oracle is at most the OW-PCVA advantage of
`owPcaReduction`.

Plan.
* Couple `jointRun` with game G2 run in the state of `owPcaReduction` (the table `T` and the log
  of coin and key queries) by `relTriple_simulateQ_run_until_bad`. The bad event is the touched
  event, and the state relation is that of `measureETVDist_jointRun_freshKeyRun` without the
  exclusion of `m*`; the real challenge key `h m*` is coupled with `T c*`. Outside the touched
  event, `m*` decrypts correctly and every message of `hashed` is in the reduction's log.
* `CouplingPost.apply_le_add` gives that the left event is at most the probability, in that G2 run,
  that `m*` is logged and decrypts correctly.
* That G2 run is the run of `owPcaReduction` inside `OW_PCVA_Experiment` under
  `TTransform.runtime`, after the lazy-to-eager conversion of the coin oracle and swapping the
  draw of `m*` before the pre-challenge phase. When `m*` is logged and decrypts correctly, every
  message accepted by the plaintext-checking oracle against `c*` equals `m*`, so the reduction
  outputs `m*`. -/
theorem prEvent_jointRun_hashed_le
    [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K]
    [Fintype M] (adv : IND_CCA_Adversary (uKEM pke prf)) :
    Pr{let z ← jointRun adv}[z.2.touched = false ∧ z.2.hashed = true] ≤
      OW_PCVA_Advantage TTransform.runtime (owPcaReduction adv) :=
  (hashed_transfer adv).trans ((hashedG2Run_le_guess adv).trans (hashedG2Trace_guess_le_OW adv))

/-- **Joint bad-event bound.** The joint bad event of `jointRun` has probability at most
`(qH₁ + qH₂ + qD₁ + qD₂ + 1) * δ + qD₁ / |M| + OW_PCVA(owPcaReduction adv)`. The decryption-error
term appears once. -/
theorem prEvent_jointRun_bad_le
    [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K]
    [Fintype M] {δ : ℝ≥0∞} (hδ : pke.deltaCorrect δ)
    (adv : IND_CCA_Adversary (uKEM pke prf))
    {qH₁ qD₁ qH₂ qD₂ : ℕ} (hq : IND_CCA_MakesAtMostQueries adv qH₁ qD₁ qH₂ qD₂) :
    Pr{let z ← jointRun adv}[z.2.bad = true] ≤
      ((qH₁ + qH₂ + qD₁ + qD₂ + 1 : ℕ) : ℝ≥0∞) * δ +
        (qD₁ : ℝ≥0∞) / (Fintype.card M : ℝ≥0∞) +
        OW_PCVA_Advantage TTransform.runtime (owPcaReduction adv) := by
  have hsplit : Pr{let z ← jointRun adv}[z.2.bad = true] ≤
      Pr{let z ← jointRun adv}[z.2.touched = true ∨
        ((z.2.touched = false ∧ z.2.hashed = true) ∨ z.2.decapsed = true)] := by
    refine prEvent_mono _ _ _ fun z hz => ?_
    rcases z with ⟨b, ⟨t, h, d⟩⟩
    cases t <;> cases h <;> cases d <;> simp_all [JointFlags.bad]
  refine hsplit.trans ((prEvent_or_le _ _ _).trans ?_)
  rw [add_assoc]
  refine add_le_add (prEvent_jointRun_touched_le hδ adv hq) ((prEvent_or_le _ _ _).trans ?_)
  exact (add_comm _ _).le.trans
    (add_le_add (prEvent_jointRun_decapsed_le adv hq) (prEvent_jointRun_hashed_le adv))

/-- **Joint hop.** Replacing game G1 by game G3 changes the bias by at most twice the joint bad
event: `2 * (qH₁ + qH₂ + qD₁ + qD₂ + 1) * δ + 2 * qD₁ / |M| + 2 * OW_PCVA(owPcaReduction adv)`. -/
theorem hop_joint
    [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K]
    [Fintype M] {δ : ℝ≥0∞} (hδ : pke.deltaCorrect δ)
    (adv : IND_CCA_Adversary (uKEM pke prf))
    {qH₁ qD₁ qH₂ qD₂ : ℕ} (hq : IND_CCA_MakesAtMostQueries adv qH₁ qD₁ qH₂ qD₂) :
    fallbackLazyBias adv ≤ freshKeyBias adv +
      2 * (((qH₁ + qH₂ + qD₁ + qD₂ + 1 : ℕ) : ℝ≥0∞) * δ) +
      2 * ((qD₁ : ℝ≥0∞) / (Fintype.card M : ℝ≥0∞)) +
      2 * OW_PCVA_Advantage TTransform.runtime (owPcaReduction adv) := by
  have hBias : fallbackLazyBias adv = (𝒟[Prod.fst <$> jointRun adv]).boolBias := by
    change (𝒟[fallbackRun adv]).boolBias = _
    rw [evalDist_fallbackRun_eq_jointRun]
  have hFresh : freshKeyBias adv = (𝒟[freshKeyRun adv]).boolBias := rfl
  have hDist : (𝒟[Prod.fst <$> jointRun adv]).boolDist 𝒟[freshKeyRun adv] ≤
      measureETVDist (Prod.fst <$> jointRun adv) (freshKeyRun adv) := by
    unfold MeasureTheory.Measure.boolDist measureETVDist
    exact MeasureTheory.Measure.absDiff_apply_le_statEDist _ _ (measurableSet_singleton true)
  have hBad := (hDist.trans (measureETVDist_jointRun_freshKeyRun adv)).trans
    (prEvent_jointRun_bad_le hδ adv hq)
  rw [hBias, hFresh]
  refine (MeasureTheory.Measure.boolBias_le_add_two_mul_boolDist
    𝒟[Prod.fst <$> jointRun adv] 𝒟[freshKeyRun adv]).trans ?_
  calc (𝒟[freshKeyRun adv]).boolBias +
        2 * (𝒟[Prod.fst <$> jointRun adv]).boolDist 𝒟[freshKeyRun adv]
      ≤ (𝒟[freshKeyRun adv]).boolBias +
          2 * (((qH₁ + qH₂ + qD₁ + qD₂ + 1 : ℕ) : ℝ≥0∞) * δ +
            (qD₁ : ℝ≥0∞) / (Fintype.card M : ℝ≥0∞) +
            OW_PCVA_Advantage TTransform.runtime (owPcaReduction adv)) := by
        gcongr
    _ = _ := by ring

/-- A uniform Boolean draw has zero bias. -/
lemma boolBias_evalDist_uniform_bool :
    (𝒟[($ᵗ Bool : ProbComp Bool)]).boolBias = 0 := by
  have hT : 𝒟[($ᵗ Bool : ProbComp Bool)] {true} = 2⁻¹ := by
    rw [SampleableType.evalDist_uniformSample_singleton, Fintype.card_bool]
    simp
  have hF : 𝒟[($ᵗ Bool : ProbComp Bool)] {false} = 2⁻¹ := by
    rw [SampleableType.evalDist_uniformSample_singleton, Fintype.card_bool]
    simp
  have htotal : 𝒟[($ᵗ Bool : ProbComp Bool)] {true} +
      𝒟[($ᵗ Bool : ProbComp Bool)] {false} = 1 := by
    rw [hT, hF, ENNReal.inv_two_add_inv_two]
  rw [MeasureTheory.Measure.boolBias_eq_two_mul_absDiff_half _ htotal, hT, one_div]
  simp

/-- Xoring a uniform bit with a fixed bit gives a uniform bit. -/
lemma evalDist_beq_const_uniform_bool (z : Bool) :
    𝒟[($ᵗ Bool : ProbComp Bool) >>= fun b => (pure (b == z) : ProbComp Bool)] =
      𝒟[($ᵗ Bool : ProbComp Bool)] := by
  cases z
  · have hbij : Function.Bijective (not : Bool → Bool) :=
      Function.Involutive.bijective Bool.not_not
    have hnot : ∀ b : Bool, (b == false) = !b := by decide
    simp only [hnot]
    rw [evalDist_bind_bijective_of_uniform _ SampleableType.evalDist_uniformSample not hbij pure]
    simp
  · simp

/-- Selecting one of two independent uniform keys by a fixed bit gives one uniform key. -/
lemma evalDist_select_uniform_key [SampleableType K] {β : Type} [MeasurableSpace β] (b : Bool)
    (F : K → ProbComp β) :
    𝒟[($ᵗ K : ProbComp K) >>= fun kR => ($ᵗ K : ProbComp K) >>= fun kRand =>
        F (if b then kR else kRand)] =
      𝒟[($ᵗ K : ProbComp K) >>= F] := by
  cases b
  · change 𝒟[($ᵗ K : ProbComp K) >>= fun _ => ($ᵗ K : ProbComp K) >>= F] =
      𝒟[($ᵗ K : ProbComp K) >>= F]
    exact OracleComp.evalDist_bind_const _ _
  · change 𝒟[($ᵗ K : ProbComp K) >>= fun kR => ($ᵗ K : ProbComp K) >>= fun _ => F kR] =
      𝒟[($ᵗ K : ProbComp K) >>= F]
    exact evalDist_bind_congr _ _ _ fun kR => OracleComp.evalDist_bind_const _ _

/-- Xoring a uniform bit with the output of any Boolean computation gives a uniform bit. -/
lemma evalDist_xor_uniform_bool (Z : ProbComp Bool) :
    𝒟[($ᵗ Bool : ProbComp Bool) >>= fun b => Z >>= fun z => (pure (b == z) : ProbComp Bool)] =
      𝒟[($ᵗ Bool : ProbComp Bool)] :=
  calc 𝒟[($ᵗ Bool : ProbComp Bool) >>= fun b => Z >>= fun z =>
          (pure (b == z) : ProbComp Bool)]
      = 𝒟[Z >>= fun z => ($ᵗ Bool : ProbComp Bool) >>= fun b =>
          (pure (b == z) : ProbComp Bool)] := evalDist_bind_bind_swap_of_countable _ _ _
    _ = 𝒟[Z >>= fun _ => ($ᵗ Bool : ProbComp Bool)] :=
          evalDist_bind_congr _ _ _ fun z => evalDist_beq_const_uniform_bool z
    _ = 𝒟[($ᵗ Bool : ProbComp Bool)] := OracleComp.evalDist_bind_const _ _

/-- With a fresh uniform challenge key, the post-challenge experiment has a uniform bit for every
post-challenge computation `P`, because the selected key is a single uniform draw. -/
lemma evalDist_fresh_key_experiment [SampleableType M] [SampleableType K]
    (c : M → C) (P : C → K → ProbComp Bool) :
    𝒟[($ᵗ Bool : ProbComp Bool) >>= fun b => ($ᵗ M : ProbComp M) >>= fun msg =>
        ($ᵗ K : ProbComp K) >>= fun kR => ($ᵗ K : ProbComp K) >>= fun kRand =>
          P (c msg) (if b then kR else kRand) >>= fun b' => (pure (b == b') : ProbComp Bool)] =
      𝒟[($ᵗ Bool : ProbComp Bool)] := by
  have hb : ∀ b : Bool,
      𝒟[($ᵗ M : ProbComp M) >>= fun msg => ($ᵗ K : ProbComp K) >>= fun kR =>
          ($ᵗ K : ProbComp K) >>= fun kRand =>
            P (c msg) (if b then kR else kRand) >>= fun b' =>
              (pure (b == b') : ProbComp Bool)] =
        𝒟[(($ᵗ M : ProbComp M) >>= fun msg => ($ᵗ K : ProbComp K) >>= fun k =>
            P (c msg) k) >>= fun z => (pure (b == z) : ProbComp Bool)] := by
    intro b
    calc 𝒟[($ᵗ M : ProbComp M) >>= fun msg => ($ᵗ K : ProbComp K) >>= fun kR =>
            ($ᵗ K : ProbComp K) >>= fun kRand =>
              P (c msg) (if b then kR else kRand) >>= fun b' =>
                (pure (b == b') : ProbComp Bool)]
        = 𝒟[($ᵗ M : ProbComp M) >>= fun msg => ($ᵗ K : ProbComp K) >>= fun k =>
            P (c msg) k >>= fun b' => (pure (b == b') : ProbComp Bool)] :=
          evalDist_bind_congr _ _ _ fun msg => evalDist_select_uniform_key b
            (fun k => P (c msg) k >>= fun b' => (pure (b == b') : ProbComp Bool))
      _ = 𝒟[(($ᵗ M : ProbComp M) >>= fun msg => ($ᵗ K : ProbComp K) >>= fun k =>
            P (c msg) k) >>= fun z => (pure (b == z) : ProbComp Bool)] := by
          simp only [bind_assoc]
  refine (evalDist_bind_congr _ _ _ hb).trans ?_
  exact evalDist_xor_uniform_bool _

/-- Post-processing a stateful computation by a pure map does not change its run from a fixed
state. -/
lemma run'_bind_pure_map {σ α β : Type} (x : StateT σ ProbComp α) (f : α → β) (s : σ) :
    (x >>= fun a => (pure (f a) : StateT σ ProbComp β)).run' s =
      x.run' s >>= fun a => (pure (f a) : ProbComp β) := by
  rw [StateT.run'_bind']
  simp [StateT.run', map_eq_bind_pure_comp, bind_assoc]
  rfl

/-- Under a fresh uniform challenge key, the game run from any starting cache has the uniform bit
law, whatever the pre-challenge phase and the decapsulation oracle are. -/
lemma evalDist_ccaExp_run'_fresh
    [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K]
    (g : M → R) (pk : PK)
    (coin : M → StateT (C →ₒ K).QueryCache ProbComp R)
    (hk : M → StateT (C →ₒ K).QueryCache ProbComp K)
    (dec : C → StateT (C →ₒ K).QueryCache ProbComp (Option K))
    (adv : IND_CCA_Adversary (uKEM pke prf)) (s0 : (C →ₒ K).QueryCache) :
    𝒟[(ccaExp pk coin hk dec (encChal pke pk g fun _ _ => liftM ($ᵗ K : ProbComp K)) adv).run'
        s0] = 𝒟[($ᵗ Bool : ProbComp Bool)] := by
  unfold ccaExp
  rw [StateT.run'_bind']
  refine Eq.trans (evalDist_bind_congr _ _ (fun _ => ($ᵗ Bool : ProbComp Bool)) fun p => ?_)
    (OracleComp.evalDist_bind_const _ _)
  obtain ⟨st, s1⟩ := p
  simp only [encChal, StateT.run'_liftM_bind, bind_assoc, pure_bind, run'_bind_pure_map]
  exact evalDist_fresh_key_experiment (fun msg => pke.encrypt pk msg (g msg))
    (fun c k => (simulateQ (ccaHandler coin hk fun x => if x = c then pure none else dec x)
      (adv.postChallenge st c k)).run' s1)

/-- In G3 the challenge key is uniform and independent of the challenge bit, so the game has bias
zero. -/
theorem freshKeyBias_eq_zero
    [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K]
    [Fintype M] (adv : IND_CCA_Adversary (uKEM pke prf)) :
    freshKeyBias adv = 0 := by
  unfold freshKeyBias
  refine (congrArg MeasureTheory.Measure.boolBias ?_).trans boolBias_evalDist_uniform_bool
  refine Eq.trans (evalDist_bind_congr _ _ (fun _ => ($ᵗ Bool : ProbComp Bool)) fun g => ?_)
    (OracleComp.evalDist_bind_const _ _)
  refine Eq.trans (evalDist_bind_congr _ _ (fun _ => ($ᵗ Bool : ProbComp Bool)) fun kp => ?_)
    (OracleComp.evalDist_bind_const _ _)
  obtain ⟨pk, _⟩ := kp
  exact evalDist_ccaExp_run'_fresh g pk (fun msg => pure (g msg))
    (fun msg => (C →ₒ K).randomOracle (pke.encrypt pk msg (g msg)))
    (fun c => some <$> (C →ₒ K).randomOracle c) adv ∅

end FujisakiOkamoto.UTransformSecurity

end
