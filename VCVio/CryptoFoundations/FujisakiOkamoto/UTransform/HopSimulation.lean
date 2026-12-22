/-
Copyright (c) 2026 Skas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skas
-/

module

public import VCVio.CryptoFoundations.FujisakiOkamoto.UTransform.SimBad
public import VCVio.CryptoFoundations.FujisakiOkamoto.UTransform.LazyGames
public import VCVio.ProgramLogic.Relational.SimulateQ.UntilBadCoupling
public import VCVio.CryptoFoundations.FujisakiOkamoto.UTransform.HopSimulationHandlers

/-!
# Joint coupling of games G1 and G3 for the implicit-rejection U-transform

Game G1 (`fallbackRun`) answers decapsulation with the secret key and keys hash queries by the
key table `h`. Game G3 (`freshKeyRun`) answers both from a secret-key-free table `T` on
ciphertexts and gives a fresh uniform challenge key. This file couples the two games in one
until-bad coupling, with one bad event on the G1 side.

`jointRun` is game G1 with the coin table `g` eager, the key table `h` and the rejection fallback
lazy, and logs of the messages it touches. A message is touched when its coins are read: by a coin
or key query, by a decapsulation query that decrypts to it, or as the challenge message. Its
`JointFlags` record three events:

* `touched`: a touched message `x` fails to decrypt `encrypt pk x (g x)`;
* `hashed`: the challenge message was queried to the key oracle, in either phase;
* `decapsed`: a valid decapsulation returned the key of the challenge message.

Until one of them occurs, `h x` for a touched message `x ≠ m*` is coupled with `T` at
`encrypt pk x (g x)`, the fallback with `T` elsewhere, and the challenge key `h m*` with the fresh
key of G3 (`measureETVDist_jointRun_freshKeyRun`).

The previous design bounded G1 → G2 by the touched event and G2 → G3 by the event that `T(c*)` is
read. The second event contains the decryption failure of `m*` and of any hashed `m'` with
`encrypt pk m' (g m') = c*`, both already in the touched event, so the decryption-error term was
paid twice. The joint coupling pays it once.
-/

public section

open OracleComp OracleSpec ENNReal MeasureTheory
open KEMScheme PRFScheme
open OracleComp.ProgramLogic.Relational

namespace FujisakiOkamoto.UTransformSecurity

variable {M PK SK R C KPRF K : Type}
  [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K]
  {pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C} {prf : PRFScheme KPRF C K}

/-! ### The state relation of the joint coupling -/

section rel

variable (pke) (pk : PK) (sk : SK) (g : M → R)

/-- The state relation of the joint coupling between the state of `jointExp` (key cache `h`,
fallback cache `F`, logs) and the ciphertext table `T` of game G3. The challenge message is read
from the log. -/
structure JRel (s : JointState M K C) (T : (C →ₒ K).QueryCache) : Prop where
  key : ∀ x k, s.1.1 x = some k → s.2.chal ≠ some x → T (pke.encrypt pk x (g x)) = some k
  fb : ∀ c k, s.1.2 c = some k → T c = some k
  tbl : ∀ c k, T c = some k →
    (∃ x, s.2.chal ≠ some x ∧ s.1.1 x = some k ∧ pke.encrypt pk x (g x) = c) ∨ s.1.2 c = some k
  cached : ∀ x k, s.1.1 x = some k → x ∈ s.2.hashed ∨ x ∈ s.2.decapsed ∨ s.2.chal = some x
  fbValid : ∀ c k, s.1.2 c = some k → ∀ x, pke.decrypt sk c = some x →
    pke.encrypt pk x (g x) ≠ c
  hashed : ∀ x ∈ s.2.hashed, x ∈ s.2.touched
  decapsed : ∀ x ∈ s.2.decapsed, pke.decrypt sk (pke.encrypt pk x (g x)) = some x

omit [DecidableEq C] [SampleableType M] [SampleableType R] in
lemma touchedBad_eq_false_iff (l : List M) :
    touchedBad pke pk sk g l = false ↔
      ∀ x ∈ l, pke.decrypt sk (pke.encrypt pk x (g x)) = some x := by
  simp [touchedBad]

omit [DecidableEq C] [SampleableType M] [SampleableType R] in
lemma touchedBad_eq_true_of_not (l : List M) {x : M} (hx : x ∈ l)
    (hbad : pke.decrypt sk (pke.encrypt pk x (g x)) ≠ some x) :
    touchedBad pke pk sk g l = true := by
  simp only [touchedBad, List.any_eq_true, decide_eq_true_eq]
  exact ⟨x, hx, hbad⟩

omit [DecidableEq C] [SampleableType M] [SampleableType R] in
lemma touchedBad_mono {l l' : List M} (h : ∀ x ∈ l, x ∈ l')
    (hb : touchedBad pke pk sk g l = true) : touchedBad pke pk sk g l' = true := by
  simp only [touchedBad, List.any_eq_true, decide_eq_true_eq] at hb ⊢
  obtain ⟨x, hx, hbad⟩ := hb
  exact ⟨x, h x hx, hbad⟩

omit [DecidableEq C] [SampleableType R] in
lemma jointFlags_bad_iff (l : JointLog M) :
    (jointFlags pke pk sk g l).bad = true ↔
      touchedBad pke pk sk g l.touched = true ∨
        ∃ m, l.chal = some m ∧ (m ∈ l.hashed ∨ m ∈ l.decapsed) := by
  rcases hc : l.chal with _ | m <;>
    simp [jointFlags, JointFlags.bad, hc, Bool.or_eq_true, or_assoc]

omit [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] in
/-- Correctly decrypting messages with the same ciphertext are equal. -/
lemma eq_of_encrypt_eq {x x' : M} (hx : pke.decrypt sk (pke.encrypt pk x (g x)) = some x)
    (hx' : pke.decrypt sk (pke.encrypt pk x' (g x')) = some x')
    (he : pke.encrypt pk x (g x) = pke.encrypt pk x' (g x')) : x = x' := by
  rw [he, hx'] at hx
  exact (Option.some.inj hx).symm

variable {pke pk sk g}

namespace JRel

variable {s : JointState M K C} {T : (C →ₒ K).QueryCache}

omit [SampleableType K] in
omit [DecidableEq C] [SampleableType M] [SampleableType R] in
/-- Outside the touched event, a cached key that is not the challenge key belongs to a message that
decrypts correctly. -/
lemma correct (hR : JRel pke pk sk g s T) (htb : touchedBad pke pk sk g s.2.touched = false)
    {x : M} {k : K} (hx : s.1.1 x = some k) (hc : s.2.chal ≠ some x) :
    pke.decrypt sk (pke.encrypt pk x (g x)) = some x := by
  rcases hR.cached x k hx with h | h | h
  · exact (touchedBad_eq_false_iff pke pk sk g _).1 htb x (hR.hashed x h)
  · exact hR.decapsed x h
  · exact absurd h hc

omit [SampleableType K] in
omit [DecidableEq C] [SampleableType M] [SampleableType R] in
/-- The key cache at a correctly decrypting message that is not the challenge message agrees with
the table at its ciphertext. -/
lemma key_eq (hR : JRel pke pk sk g s T) (htb : touchedBad pke pk sk g s.2.touched = false)
    {x : M} (hx : pke.decrypt sk (pke.encrypt pk x (g x)) = some x) (hc : s.2.chal ≠ some x) :
    s.1.1 x = T (pke.encrypt pk x (g x)) := by
  rcases hk : s.1.1 x with _ | k
  · rcases hT : T (pke.encrypt pk x (g x)) with _ | k
    · rfl
    · rcases hR.tbl _ k hT with ⟨x', hc', hx', he⟩ | hF
      · have := eq_of_encrypt_eq pke pk sk g (hR.correct htb hx' hc') hx he
        subst this
        rw [hk] at hx'
        cases hx'
      · exact absurd rfl (hR.fbValid _ k hF x hx)
  · exact (hR.key x k hk hc).symm

omit [SampleableType K] in
omit [DecidableEq C] [SampleableType M] [SampleableType R] in
/-- The fallback cache at a ciphertext outside the valid ciphertexts agrees with the table. -/
lemma fb_eq (hR : JRel pke pk sk g s T) (htb : touchedBad pke pk sk g s.2.touched = false)
    {c : C} (hc : ∀ x, pke.decrypt sk c = some x → pke.encrypt pk x (g x) ≠ c) :
    s.1.2 c = T c := by
  rcases hF : s.1.2 c with _ | k
  · rcases hT : T c with _ | k
    · rfl
    · rcases hR.tbl c k hT with ⟨x', hc', hx', he⟩ | hF'
      · have hd := hR.correct htb hx' hc'
        rw [he] at hd
        exact absurd he (hc x' hd)
      · rw [hF] at hF'
        cases hF'
  · exact (hR.fb c k hF).symm

omit [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K] in
/-- The relation survives a log update that keeps the challenge, extends the hashed and
decapsulated logs, and keeps their invariants. -/
lemma of_log (hR : JRel pke pk sk g s T) {l' : JointLog M} (hchal : l'.chal = s.2.chal)
    (hh : ∀ x ∈ s.2.hashed, x ∈ l'.hashed) (hd : ∀ x ∈ s.2.decapsed, x ∈ l'.decapsed)
    (hh' : ∀ x ∈ l'.hashed, x ∈ l'.touched)
    (hd' : ∀ x ∈ l'.decapsed, pke.decrypt sk (pke.encrypt pk x (g x)) = some x) :
    JRel pke pk sk g (s.1, l') T where
  key x k hx hc := hR.key x k hx (hchal ▸ hc)
  fb := hR.fb
  tbl c k hT := by
    rcases hR.tbl c k hT with ⟨x, hc, hx, he⟩ | hF
    · exact Or.inl ⟨x, hchal ▸ hc, hx, he⟩
    · exact Or.inr hF
  cached x k hx := by
    rcases hR.cached x k hx with h | h | h
    · exact Or.inl (hh x h)
    · exact Or.inr (Or.inl (hd x h))
    · exact Or.inr (Or.inr (hchal ▸ h))
  fbValid := hR.fbValid
  hashed := hh'
  decapsed := hd'

omit [SampleableType M] [SampleableType R] [SampleableType K] in
/-- A fresh key at a message `x` that is not the challenge message, recorded in the hashed or
decapsulated log, and a fresh table entry at its ciphertext, with the same value. -/
lemma insertKey (hR : JRel pke pk sk g s T) {x : M} (k : K) (hx : s.1.1 x = none)
    (hT : T (pke.encrypt pk x (g x)) = none) (hc : s.2.chal ≠ some x)
    (hlog : x ∈ s.2.hashed ∨ x ∈ s.2.decapsed) :
    JRel pke pk sk g ((s.1.1.cacheQuery x k, s.1.2), s.2)
      (T.cacheQuery (pke.encrypt pk x (g x)) k) where
  key x' k' hx' hc' := by
    by_cases hxx : x' = x
    · subst hxx
      simp only [QueryCache.cacheQuery_self, Option.some.injEq] at hx'
      simp [hx']
    · rw [QueryCache.cacheQuery_of_ne _ _ hxx] at hx'
      have h := hR.key x' k' hx' hc'
      have hne : pke.encrypt pk x' (g x') ≠ pke.encrypt pk x (g x) := by
        intro he
        rw [he, hT] at h
        cases h
      rw [QueryCache.cacheQuery_of_ne _ _ hne, h]
  fb c k' hF := by
    have h := hR.fb c k' hF
    have hne : c ≠ pke.encrypt pk x (g x) := by
      rintro rfl
      rw [hT] at h
      cases h
    rw [QueryCache.cacheQuery_of_ne _ _ hne, h]
  tbl c k' hT' := by
    by_cases hce : c = pke.encrypt pk x (g x)
    · subst hce
      simp only [QueryCache.cacheQuery_self, Option.some.injEq] at hT'
      exact Or.inl ⟨x, hc, by simp [hT'], rfl⟩
    · rw [QueryCache.cacheQuery_of_ne _ _ hce] at hT'
      rcases hR.tbl c k' hT' with ⟨x', hc', hx', he⟩ | hF
      · have hxx : x' ≠ x := by
          rintro rfl
          rw [hx] at hx'
          cases hx'
        exact Or.inl ⟨x', hc', by rw [QueryCache.cacheQuery_of_ne _ _ hxx, hx'], he⟩
      · exact Or.inr hF
  cached x' k' hx' := by
    by_cases hxx : x' = x
    · subst hxx
      rcases hlog with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rw [QueryCache.cacheQuery_of_ne _ _ hxx] at hx'
      exact hR.cached x' k' hx'
  fbValid := hR.fbValid
  hashed := hR.hashed
  decapsed := hR.decapsed

omit [DecidableEq M] [SampleableType M] [SampleableType R] [SampleableType K] in
/-- A fresh fallback value at a ciphertext outside the valid ciphertexts, and a fresh table entry
there, with the same value. -/
lemma insertFb (hR : JRel pke pk sk g s T) {c : C} (k : K) (hF : s.1.2 c = none)
    (hT : T c = none) (hc : ∀ x, pke.decrypt sk c = some x → pke.encrypt pk x (g x) ≠ c) :
    JRel pke pk sk g ((s.1.1, s.1.2.cacheQuery c k), s.2) (T.cacheQuery c k) where
  key x k' hx hc' := by
    have h := hR.key x k' hx hc'
    have hne : pke.encrypt pk x (g x) ≠ c := by
      intro he
      rw [he, hT] at h
      cases h
    rw [QueryCache.cacheQuery_of_ne _ _ hne, h]
  fb c' k' hF' := by
    by_cases hcc : c' = c
    · subst hcc
      simpa using hF'
    · rw [QueryCache.cacheQuery_of_ne _ _ hcc] at hF' ⊢
      exact hR.fb c' k' hF'
  tbl c' k' hT' := by
    by_cases hcc : c' = c
    · subst hcc
      exact Or.inr (by simpa using hT')
    · rw [QueryCache.cacheQuery_of_ne _ _ hcc] at hT'
      rw [QueryCache.cacheQuery_of_ne _ _ hcc]
      exact hR.tbl c' k' hT'
  cached := hR.cached
  fbValid c' k' hF' := by
    by_cases hcc : c' = c
    · subst hcc
      exact hc
    · rw [QueryCache.cacheQuery_of_ne _ _ hcc] at hF'
      exact hR.fbValid c' k' hF'
  hashed := hR.hashed
  decapsed := hR.decapsed

omit [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K] in
/-- The challenge: a fresh key at the challenge message, recorded as touched and as the
challenge. The table is unchanged. -/
lemma insertChal (hR : JRel pke pk sk g s T) {m : M} (k : K) (hx : s.1.1 m = none)
    (hc : s.2.chal = none) :
    JRel pke pk sk g ((s.1.1.cacheQuery m k, s.1.2),
      { s.2 with touched := m :: s.2.touched, chal := some m }) T where
  key x k' hx' hc' := by
    have hxm : x ≠ m := fun h => hc' (by rw [h])
    rw [QueryCache.cacheQuery_of_ne _ _ hxm] at hx'
    exact hR.key x k' hx' (by rw [hc]; simp)
  fb := hR.fb
  tbl c k' hT := by
    rcases hR.tbl c k' hT with ⟨x, -, hx', he⟩ | hF
    · have hxm : x ≠ m := by
        rintro rfl
        rw [hx] at hx'
        cases hx'
      refine Or.inl ⟨x, by simpa using fun h => hxm h.symm, ?_, he⟩
      rw [QueryCache.cacheQuery_of_ne _ _ hxm, hx']
    · exact Or.inr hF
  cached x k' hx' := by
    by_cases hxm : x = m
    · exact Or.inr (Or.inr (by simp [hxm]))
    · rw [QueryCache.cacheQuery_of_ne _ _ hxm] at hx'
      rcases hR.cached x k' hx' with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · rw [hc] at h
        cases h
  fbValid := hR.fbValid
  hashed x hx := List.mem_cons_of_mem _ (hR.hashed x hx)
  decapsed := hR.decapsed

end JRel

end rel

/-! ### One query of the joint coupling -/

lemma relTriple_map_randomOracle {D₁ D₂ α β : Type} [DecidableEq D₁] [DecidableEq D₂]
    (x : D₁) (y : D₂) (c₁ : (D₁ →ₒ K).QueryCache) (c₂ : (D₂ →ₒ K).QueryCache)
    (f₁ : K × (D₁ →ₒ K).QueryCache → α) (f₂ : K × (D₂ →ₒ K).QueryCache → β)
    {P : α → β → Prop} (hc : c₁ x = c₂ y)
    (hnone : c₁ x = none → ∀ k, P (f₁ (k, c₁.cacheQuery x k)) (f₂ (k, c₂.cacheQuery y k)))
    (hsome : ∀ k, c₁ x = some k → P (f₁ (k, c₁)) (f₂ (k, c₂))) :
    RelTriple (f₁ <$> ((D₁ →ₒ K).randomOracle x).run c₁)
      (f₂ <$> ((D₂ →ₒ K).randomOracle y).run c₂) P := by
  rcases h₁ : c₁ x with _ | k
  · have h₂ : c₂ y = none := hc ▸ h₁
    rw [QueryImpl.withCaching_run_none _ h₁, QueryImpl.withCaching_run_none _ h₂, Functor.map_map,
      Functor.map_map]
    refine relTriple_map (relTriple_post_mono relTriple_uniformSample_refl ?_)
    rintro a b rfl
    exact hnone h₁ a
  · have h₂ : c₂ y = some k := hc ▸ h₁
    rw [QueryImpl.withCaching_run_some _ h₁, QueryImpl.withCaching_run_some _ h₂, map_pure,
      map_pure]
    exact relTriple_pure_pure (hsome k h₁)

lemma relTriple_of_forall_left {α β : Type} {A : ProbComp α} {B : ProbComp β}
    {P : α → β → Prop} (h : ∀ a ∈ support A, ∀ b, P a b) : RelTriple A B P :=
  relTriple_post_mono (relTriple_prod (P := fun a => a ∈ support A) (Q := fun _ => True)
    (fun _ ha => ha) fun _ _ => trivial) fun a b hab => h a hab.1 b

lemma relTriple_map_left_of_forall {α β γ : Type} {A : ProbComp α} {B : ProbComp β} (f : α → γ)
    {P : γ → β → Prop} (h : ∀ a b, P (f a) b) : RelTriple (f <$> A) B P := by
  have h' := relTriple_map (f := f) (g := id)
    (relTriple_post_const (oa := A) (ob := B) (R := fun a b => P (f a) (id b)) h)
  simpa using h'

section comps

variable (pke) (pk : PK) (sk : SK) (g : M → R)


omit [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K] in
lemma jCoin_run (x : M) (s : JointState M K C) :
    (jCoin g x).run s = pure (g x, (s.1, { s.2 with touched := x :: s.2.touched })) := by
  simp [jCoin, jointLog_run]

omit [DecidableEq C] [SampleableType M] in
lemma jKey_run (x : M) (s : JointState M K C) :
    (jKey x).run s = (fun p => (p.1, ((p.2, s.1.2),
      { s.2 with touched := x :: s.2.touched, hashed := x :: s.2.hashed }))) <$>
        ((M →ₒ K).randomOracle x).run s.1.1 := by
  simp [jKey, jointLog_run, jointKeyRead_run]

omit [SampleableType R] in
omit [SampleableType M] in
lemma jDec_run_none {c : C} (hd : pke.decrypt sk c = none) (s : JointState M K C) :
    (jDec pke pk sk g c).run s = (fun p => (some p.1, ((s.1.1, p.2), s.2))) <$>
      ((C →ₒ K).randomOracle c).run s.1.2 := by
  simp [jDec, jointTouchDec, decapsOf, hd, jointFallback_run]

omit [SampleableType R] in
omit [SampleableType M] in
lemma jDec_run_valid {c : C} {x : M} (hd : pke.decrypt sk c = some x)
    (he : pke.encrypt pk x (g x) = c) (s : JointState M K C) :
    (jDec pke pk sk g c).run s = (fun p => (some p.1, ((p.2, s.1.2),
      { s.2 with touched := x :: s.2.touched, decapsed := x :: s.2.decapsed }))) <$>
        ((M →ₒ K).randomOracle x).run s.1.1 := by
  simp [jDec, jointTouchDec, decapsOf, hd, he, jointLog_run, jointKeyRead_run]

omit [SampleableType R] in
omit [SampleableType M] in
lemma jDec_run_invalid {c : C} {x : M} (hd : pke.decrypt sk c = some x)
    (he : pke.encrypt pk x (g x) ≠ c) (s : JointState M K C) :
    (jDec pke pk sk g c).run s = (fun p => (some p.1, ((s.1.1, p.2),
      { s.2 with touched := x :: s.2.touched }))) <$>
        ((C →ₒ K).randomOracle c).run s.1.2 := by
  simp [jDec, jointTouchDec, decapsOf, hd, he, jointLog_run, jointFallback_run]

lemma fDec_run (c : C) (T : (C →ₒ K).QueryCache) :
    (fDec (K := K) c).run T = (fun p => (some p.1, p.2)) <$> ((C →ₒ K).randomOracle c).run T := by
  simp [fDec]

end comps

namespace JRel

variable {pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C} {pk : PK} {sk : SK} {g : M → R}
  {s : JointState M K C} {T : (C →ₒ K).QueryCache}

omit [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K] in
lemma touch (hR : JRel pke pk sk g s T) (x : M) :
    JRel pke pk sk g (s.1, { s.2 with touched := x :: s.2.touched }) T :=
  hR.of_log rfl (fun _ h => h) (fun _ h => h)
    (fun y hy => List.mem_cons_of_mem _ (hR.hashed y hy)) hR.decapsed

omit [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K] in
lemma touchHash (hR : JRel pke pk sk g s T) (x : M) :
    JRel pke pk sk g (s.1, { s.2 with touched := x :: s.2.touched, hashed := x :: s.2.hashed })
      T :=
  hR.of_log rfl (fun _ h => List.mem_cons_of_mem _ h) (fun _ h => h)
    (fun y hy => by
      rcases List.mem_cons.1 hy with rfl | hy
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hR.hashed y hy)) hR.decapsed

omit [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K] in
lemma touchDecap (hR : JRel pke pk sk g s T) {x : M}
    (hx : pke.decrypt sk (pke.encrypt pk x (g x)) = some x) :
    JRel pke pk sk g
      (s.1, { s.2 with touched := x :: s.2.touched, decapsed := x :: s.2.decapsed }) T :=
  hR.of_log rfl (fun _ h => h) (fun _ h => List.mem_cons_of_mem _ h)
    (fun y hy => List.mem_cons_of_mem _ (hR.hashed y hy))
    (fun y hy => by
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hx
      · exact hR.decapsed y hy)

end JRel

section step

variable (pke) (pk : PK) (sk : SK) (g : M → R)

/-- The postcondition of one query of the joint coupling from the state `s`: the challenge is
unchanged, and the joint bad event holds or the answers are equal in related states. -/
@[expose]
def StepPost (s : JointState M K C) {α : Type} (p₁ : α × JointState M K C)
    (p₂ : α × (C →ₒ K).QueryCache) : Prop :=
  p₁.2.2.chal = s.2.chal ∧
    ((jointFlags pke pk sk g p₁.2.2).bad = true ∨ (p₁.1 = p₂.1 ∧ JRel pke pk sk g p₁.2 p₂.2))

variable {pke pk sk g}

omit [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K] in
lemma jCoin_step (x : M) (s : JointState M K C) (T : (C →ₒ K).QueryCache)
    (hR : JRel pke pk sk g s T) :
    RelTriple ((jCoin g x).run s) ((pure (g x) : StateT (C →ₒ K).QueryCache ProbComp R).run T)
      (StepPost pke pk sk g s) := by
  rw [jCoin_run, StateT.run_pure]
  exact relTriple_pure_pure ⟨rfl, Or.inr ⟨rfl, hR.touch x⟩⟩

omit [SampleableType R] in
lemma jKey_step (x : M) (s : JointState M K C) (T : (C →ₒ K).QueryCache)
    (hR : JRel pke pk sk g s T) (htb : touchedBad pke pk sk g s.2.touched = false) :
    RelTriple ((jKey x).run s) ((fKey pke pk g x).run T) (StepPost pke pk sk g s) := by
  rw [jKey_run, fKey, ← id_map (((C →ₒ K).randomOracle _).run T)]
  by_cases hbad : (jointFlags pke pk sk g
      { s.2 with touched := x :: s.2.touched, hashed := x :: s.2.hashed }).bad = true
  · exact relTriple_map_left_of_forall _ fun _ _ => ⟨rfl, Or.inl hbad⟩
  · rw [jointFlags_bad_iff] at hbad
    push Not at hbad
    have hcorr : pke.decrypt sk (pke.encrypt pk x (g x)) = some x := by
      by_contra h
      exact hbad.1 (touchedBad_eq_true_of_not pke pk sk g (x :: s.2.touched)
        List.mem_cons_self h)
    have hchal : s.2.chal ≠ some x := fun h => (hbad.2 x h).1 List.mem_cons_self
    refine relTriple_map_randomOracle x _ s.1.1 T _ _ (hR.key_eq htb hcorr hchal)
      (fun hnone k => ⟨rfl, Or.inr ⟨rfl, ?_⟩⟩) (fun k _ => ⟨rfl, Or.inr ⟨rfl, hR.touchHash x⟩⟩)
    have hT : T (pke.encrypt pk x (g x)) = none := (hR.key_eq htb hcorr hchal) ▸ hnone
    exact (hR.touchHash x).insertKey k hnone hT hchal (Or.inl List.mem_cons_self)

omit [SampleableType M] [SampleableType R] in
lemma jDec_step (c : C) (s : JointState M K C) (T : (C →ₒ K).QueryCache)
    (hR : JRel pke pk sk g s T) (htb : touchedBad pke pk sk g s.2.touched = false)
    (hc : ∀ m, s.2.chal = some m → c ≠ pke.encrypt pk m (g m)) :
    RelTriple ((jDec pke pk sk g c).run s) ((fDec c).run T) (StepPost pke pk sk g s) := by
  rw [fDec_run]
  rcases hd : pke.decrypt sk c with _ | x
  · rw [jDec_run_none pke pk sk g hd]
    have hfb : ∀ x, pke.decrypt sk c = some x → pke.encrypt pk x (g x) ≠ c := by
      simp [hd]
    refine relTriple_map_randomOracle c c s.1.2 T _ _ (hR.fb_eq htb hfb)
      (fun hnone k => ⟨rfl, Or.inr ⟨rfl, ?_⟩⟩) (fun k _ => ⟨rfl, Or.inr ⟨rfl, hR⟩⟩)
    exact hR.insertFb k hnone ((hR.fb_eq htb hfb) ▸ hnone) hfb
  · by_cases he : pke.encrypt pk x (g x) = c
    · rw [jDec_run_valid pke pk sk g hd he]
      have hcorr : pke.decrypt sk (pke.encrypt pk x (g x)) = some x := he ▸ hd
      have hchal : s.2.chal ≠ some x := fun h => hc x h he.symm
      subst he
      refine relTriple_map_randomOracle x _ s.1.1 T _ _ (hR.key_eq htb hcorr hchal)
        (fun hnone k => ⟨rfl, Or.inr ⟨rfl, ?_⟩⟩)
        (fun k _ => ⟨rfl, Or.inr ⟨rfl, hR.touchDecap hcorr⟩⟩)
      have hT : T (pke.encrypt pk x (g x)) = none := (hR.key_eq htb hcorr hchal) ▸ hnone
      exact (hR.touchDecap hcorr).insertKey k hnone hT hchal
        (Or.inr List.mem_cons_self)
    · rw [jDec_run_invalid pke pk sk g hd he]
      have hfb : ∀ x', pke.decrypt sk c = some x' → pke.encrypt pk x' (g x') ≠ c := by
        intro x' hx'
        rw [hd] at hx'
        cases hx'
        exact he
      refine relTriple_map_randomOracle c c s.1.2 T _ _ (hR.fb_eq htb hfb)
        (fun hnone k => ⟨rfl, Or.inr ⟨rfl, ?_⟩⟩) (fun k _ => ⟨rfl, Or.inr ⟨rfl, hR.touch x⟩⟩)
      exact (hR.touch x).insertFb k hnone ((hR.fb_eq htb hfb) ▸ hnone) hfb

end step

/-! ### Growth of the logs -/

/-- Every final log of a run of `x` is related to the initial log by `r`. -/
@[expose]
def Grows {α : Type} (r : JointLog M → JointLog M → Prop)
    (x : StateT (JointState M K C) ProbComp α) : Prop :=
  ∀ s, ∀ z ∈ support (x.run s), r s.2 z.2.2

namespace Grows

variable {r : JointLog M → JointLog M → Prop} {α β : Type}

omit [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType K] in
lemma pure (hr : ∀ l, r l l) (a : α) : Grows (K := K) (C := C) r (Pure.pure a) := by
  intro s z hz
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  exact hr _

omit [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType K] in
lemma bind (ht : ∀ l₁ l₂ l₃, r l₁ l₂ → r l₂ l₃ → r l₁ l₃)
    {x : StateT (JointState M K C) ProbComp α} {f : α → StateT (JointState M K C) ProbComp β}
    (hx : Grows r x) (hf : ∀ a, Grows r (f a)) : Grows r (x >>= f) := by
  intro s z hz
  rw [StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨p, hp, hz⟩ := hz
  exact ht _ _ _ (hx s p hp) (hf p.1 p.2 z hz)

omit [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType K] in
lemma liftM (hr : ∀ l, r l l) (x : ProbComp α) :
    Grows (K := K) (C := C) r (liftM x : StateT (JointState M K C) ProbComp α) := by
  intro s z hz
  simp only [StateT.run_liftM, support_bind, support_pure, Set.mem_iUnion,
    Set.mem_singleton_iff] at hz
  obtain ⟨a, -, rfl⟩ := hz
  exact hr _

omit [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType K] in
lemma seqRight (ht : ∀ l₁ l₂ l₃, r l₁ l₂ → r l₂ l₃ → r l₁ l₃)
    {x : StateT (JointState M K C) ProbComp α} {y : StateT (JointState M K C) ProbComp β}
    (hx : Grows r x) (hy : Grows r y) : Grows r (x *> y) := by
  rw [seqRight_eq_bind]
  exact hx.bind ht fun _ => hy

omit [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType K] in
lemma simulateQ (hr : ∀ l, r l l) (ht : ∀ l₁ l₂ l₃, r l₁ l₂ → r l₂ l₃ → r l₁ l₃)
    {ι : Type} {spec : OracleSpec ι} {impl : QueryImpl spec (StateT (JointState M K C) ProbComp)}
    (h : ∀ t, Grows r (impl t)) (oa : OracleComp spec α) : Grows r (simulateQ impl oa) := by
  intro s
  exact OracleComp.simulateQ_run_preserves_inv_of_query impl (fun s' => r s.2 s'.2)
    (fun t s' hs' z hz => ht _ _ _ hs' (h t s' z hz)) oa s (hr _)

end Grows

/-- The log extension of the handlers of `jointExp`: the touched, hashed and decapsulated logs grow
and the challenge is unchanged. -/
@[expose]
def LogExt (l l' : JointLog M) : Prop :=
  (∀ x ∈ l.touched, x ∈ l'.touched) ∧ (∀ x ∈ l.hashed, x ∈ l'.hashed) ∧
    (∀ x ∈ l.decapsed, x ∈ l'.decapsed) ∧ l'.chal = l.chal

omit [DecidableEq M] [SampleableType M] in
lemma LogExt.refl (l : JointLog M) : LogExt l l :=
  ⟨fun _ h => h, fun _ h => h, fun _ h => h, rfl⟩

omit [DecidableEq M] [SampleableType M] in
lemma LogExt.trans {l₁ l₂ l₃ : JointLog M} (h₁ : LogExt l₁ l₂) (h₂ : LogExt l₂ l₃) :
    LogExt l₁ l₃ :=
  ⟨fun x h => h₂.1 x (h₁.1 x h), fun x h => h₂.2.1 x (h₁.2.1 x h),
    fun x h => h₂.2.2.1 x (h₁.2.2.1 x h), h₂.2.2.2.trans h₁.2.2.2⟩

omit [DecidableEq M] [SampleableType M] in
lemma LogExt.trans' : ∀ l₁ l₂ l₃ : JointLog M, LogExt l₁ l₂ → LogExt l₂ l₃ → LogExt l₁ l₃ :=
  fun _ _ _ => LogExt.trans

omit [DecidableEq C] [SampleableType R] in
lemma jointFlags_bad_of_logExt (pk : PK) (sk : SK) (g : M → R) {l l' : JointLog M}
    (h : LogExt l l') (hb : (jointFlags pke pk sk g l).bad = true) :
    (jointFlags pke pk sk g l').bad = true := by
  rw [jointFlags_bad_iff] at hb ⊢
  rcases hb with hb | ⟨m, hm, hb⟩
  · exact Or.inl (touchedBad_mono pke pk sk g h.1 hb)
  · refine Or.inr ⟨m, h.2.2.2.trans hm, ?_⟩
    rcases hb with hb | hb
    · exact Or.inl (h.2.1 m hb)
    · exact Or.inr (h.2.2.1 m hb)

omit [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType K] in
lemma log_of_mem_support_map {α β : Type} (r : JointLog M → JointLog M → Prop)
    (A : ProbComp α) (f : α → β × JointState M K C) (s : JointState M K C)
    (h : ∀ a, r s.2 (f a).2.2) : ∀ z ∈ support (f <$> A), r s.2 z.2.2 := by
  intro z hz
  rw [support_map] at hz
  obtain ⟨a, -, rfl⟩ := hz
  exact h a

namespace Grows

variable {r : JointLog M → JointLog M → Prop} {α β : Type}

omit [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType K] in
lemma map (hr : ∀ l, r l l) (ht : ∀ l₁ l₂ l₃, r l₁ l₂ → r l₂ l₃ → r l₁ l₃)
    {x : StateT (JointState M K C) ProbComp α} (f : α → β) (hx : Grows r x) :
    Grows r (f <$> x) := by
  rw [map_eq_bind_pure_comp]
  exact hx.bind ht fun a => Grows.pure hr _

omit [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType K] in
lemma jointLog {f : JointLog M → JointLog M} (hf : ∀ l, r l (f l)) :
    Grows (K := K) (C := C) r (jointLog f) := by
  intro s z hz
  simp only [jointLog_run, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  exact hf _

omit [DecidableEq C] [SampleableType M] in
lemma jointKeyRead (hr : ∀ l, r l l) (x : M) : Grows (C := C) r (jointKeyRead (K := K) x) :=
  fun s => by
    rw [jointKeyRead_run]
    exact log_of_mem_support_map r _ _ s fun _ => hr _

omit [DecidableEq M] [SampleableType M] in
lemma jointFallback (hr : ∀ l, r l l) (c : C) :
    Grows (M := M) r (jointFallback (K := K) c) :=
  fun s => by
    rw [jointFallback_run]
    exact log_of_mem_support_map r _ _ s fun _ => hr _

omit [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType K] in
lemma ite (c : Prop) [Decidable c] {x y : StateT (JointState M K C) ProbComp α}
    (hx : c → Grows r x) (hy : ¬c → Grows r y) : Grows r (if c then x else y) := by
  split_ifs with h
  · exact hx h
  · exact hy h

end Grows

section grows

variable (pke) (pk : PK) (sk : SK) (g : M → R)

omit [SampleableType R] in
omit [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType K] in
lemma grows_jCoin (x : M) : Grows LogExt (jCoin (K := K) (C := C) g x) := by
  unfold jCoin
  refine Grows.seqRight (r := LogExt) LogExt.trans' ?_ (Grows.pure LogExt.refl _)
  exact Grows.jointLog fun l => ⟨fun _ h => List.mem_cons_of_mem _ h, fun _ h => h,
    fun _ h => h, rfl⟩

omit [DecidableEq C] [SampleableType M] in
lemma grows_jKey (x : M) : Grows LogExt (jKey (K := K) (C := C) x) := by
  unfold jKey
  refine Grows.seqRight (r := LogExt) LogExt.trans' ?_ (Grows.jointKeyRead LogExt.refl x)
  exact Grows.jointLog fun l => ⟨fun _ h => List.mem_cons_of_mem _ h,
    fun _ h => List.mem_cons_of_mem _ h, fun _ h => h, rfl⟩

omit [SampleableType R] in
omit [SampleableType M] in
lemma grows_jDec (c : C) : Grows LogExt (jDec (K := K) pke pk sk g c) := by
  unfold jDec
  refine Grows.seqRight (r := LogExt) LogExt.trans' ?_ ?_
  · unfold jointTouchDec
    split
    · exact Grows.jointLog fun l => ⟨fun _ h => List.mem_cons_of_mem _ h, fun _ h => h,
        fun _ h => h, rfl⟩
    · exact Grows.pure LogExt.refl _
  · unfold decapsOf
    split
    · exact (Grows.jointFallback LogExt.refl c).map LogExt.refl LogExt.trans' _
    · refine Grows.ite _ (fun _ => ?_) fun _ =>
        (Grows.jointFallback LogExt.refl c).map LogExt.refl LogExt.trans' _
      exact ((Grows.jointLog fun l => ⟨fun _ h => h, fun _ h => h,
        fun _ h => List.mem_cons_of_mem _ h, rfl⟩).seqRight LogExt.trans'
          (Grows.jointKeyRead LogExt.refl _)).map LogExt.refl LogExt.trans' _

lemma grows_handler {dec : C → StateT (JointState M K C) ProbComp (Option K)}
    (hdec : ∀ c, Grows LogExt (dec c)) (t : (IND_CCA_oracleSpec (uKEM pke prf)).Domain) :
    Grows LogExt (ccaHandler (pke := pke) (prf := prf) (jCoin g) jKey dec t) := by
  rcases t with (n | x | x) | c
  · exact Grows.liftM LogExt.refl _
  · exact grows_jCoin g x
  · exact grows_jKey x
  · exact hdec c

end grows

omit [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType K] in
lemma Grows.mono {α : Type} {r r' : JointLog M → JointLog M → Prop}
    {x : StateT (JointState M K C) ProbComp α} (hx : Grows r x) (h : ∀ l l', r l l' → r' l l') :
    Grows r' x :=
  fun s z hz => h _ _ (hx s z hz)

/-- The touched log grows. -/
@[expose]
def TouchSub (l l' : JointLog M) : Prop := ∀ x ∈ l.touched, x ∈ l'.touched

omit [DecidableEq M] [SampleableType M] in
lemma TouchSub.refl (l : JointLog M) : TouchSub l l := fun _ h => h

omit [DecidableEq M] [SampleableType M] in
lemma TouchSub.trans' : ∀ l₁ l₂ l₃ : JointLog M, TouchSub l₁ l₂ → TouchSub l₂ l₃ →
    TouchSub l₁ l₃ :=
  fun _ _ _ h₁ h₂ x h => h₂ x (h₁ x h)

lemma relTriple_liftM_run {σ₁ σ₂ α : Type} (x : ProbComp α) (s₁ : σ₁) (s₂ : σ₂)
    {P : α × σ₁ → α × σ₂ → Prop} (h : ∀ a, P (a, s₁) (a, s₂)) :
    RelTriple ((liftM x : StateT σ₁ ProbComp α).run s₁)
      ((liftM x : StateT σ₂ ProbComp α).run s₂) P := by
  simp only [StateT.run_liftM]
  refine relTriple_bind (relTriple_refl x) fun a b hab => ?_
  cases hab
  exact relTriple_pure_pure (h a)

section coupling

variable (pke) (pk : PK) (sk : SK) (g : M → R)


/-- The postcondition of the challenge of the joint coupling. -/
@[expose]
def ChalPost (p₁ : (C × K) × JointState M K C) (p₂ : (C × K) × (C →ₒ K).QueryCache) : Prop :=
  (jointFlags pke pk sk g p₁.2.2).bad = true ∨
    (p₁.1 = p₂.1 ∧ JRel pke pk sk g p₁.2 p₂.2 ∧
      ∃ m, p₁.2.2.chal = some m ∧ p₁.1.1 = pke.encrypt pk m (g m))

omit [DecidableEq C] [SampleableType M] in
lemma jointLog_keyRead_run (f : JointLog M → JointLog M) (x : M) (s : JointState M K C) :
    (jointLog f *> jointKeyRead x).run s = (fun p => (p.1, ((p.2, s.1.2), f s.2))) <$>
      ((M →ₒ K).randomOracle x).run s.1.1 := by
  simp [jointLog_run, jointKeyRead_run]

variable {pke pk sk g}

omit [DecidableEq C] [SampleableType R] in
lemma chal_step (s : JointState M K C) (T : (C →ₒ K).QueryCache)
    (hpre : touchedBad pke pk sk g s.2.touched = true ∨
      (JRel pke pk sk g s T ∧ s.2.chal = none)) :
    RelTriple ((jChal pke pk g).run s) ((fChal (K := K) pke pk g).run T)
      (ChalPost pke pk sk g) := by
  simp only [jChal, fChal, encChal, StateT.run_bind, StateT.run_liftM, bind_assoc, pure_bind]
  refine relTriple_bind (relTriple_refl _) fun msg msg' hm => ?_
  cases hm
  simp only [jointLog_keyRead_run, StateT.run_pure, bind_pure_comp, Functor.map_map]
  by_cases hbad : (jointFlags pke pk sk g
      { s.2 with touched := msg :: s.2.touched, chal := some msg }).bad = true
  · refine relTriple_map_left_of_forall _ fun _ _ => Or.inl ?_
    exact hbad
  · rw [jointFlags_bad_iff] at hbad
    push Not at hbad
    obtain ⟨htb', hm⟩ := hbad
    have htb : touchedBad pke pk sk g s.2.touched = false := by
      by_contra h
      exact htb' (touchedBad_mono pke pk sk g (fun _ hx => List.mem_cons_of_mem _ hx)
        (by simpa using h))
    obtain ⟨hR, hc⟩ := hpre.resolve_left (by simp [htb])
    have hnone : s.1.1 msg = none := by
      rcases h : s.1.1 msg with _ | k
      · rfl
      · rcases hR.cached msg k h with h' | h' | h'
        · exact absurd h' (hm msg rfl).1
        · exact absurd h' (hm msg rfl).2
        · rw [hc] at h'
          cases h'
    rw [randomOracle.run_eq, hnone]
    simp only [map_bind, map_pure]
    rw [map_eq_bind_pure_comp]
    refine relTriple_bind (relTriple_uniformSample_refl (α := K)) fun k k' hk => ?_
    cases hk
    exact relTriple_pure_pure (Or.inr ⟨rfl, hR.insertChal k hnone hc, msg, rfl, rfl⟩)

lemma handler_step (s : JointState M K C) (T : (C →ₒ K).QueryCache)
    (hR : JRel pke pk sk g s T) (htb : touchedBad pke pk sk g s.2.touched = false)
    {dec₁ : C → StateT (JointState M K C) ProbComp (Option K)}
    {dec₂ : C → StateT (C →ₒ K).QueryCache ProbComp (Option K)}
    (hdec : ∀ c, RelTriple ((dec₁ c).run s) ((dec₂ c).run T) (StepPost pke pk sk g s))
    (t : (IND_CCA_oracleSpec (uKEM pke prf)).Domain) :
    RelTriple ((ccaHandler (pke := pke) (prf := prf) (jCoin g) jKey dec₁ t).run s)
      ((ccaHandler (pke := pke) (prf := prf)
        (fun x => (pure (g x) : StateT (C →ₒ K).QueryCache ProbComp R)) (fKey pke pk g) dec₂
          t).run T)
      (StepPost pke pk sk g s) := by
  rcases t with (n | x | x) | c
  · exact relTriple_liftM_run _ s T fun _ => ⟨rfl, Or.inr ⟨rfl, hR⟩⟩
  · exact jCoin_step (M := M) (R := R) (K := K) (C := C) x s T hR
  · exact jKey_step (M := M) (R := R) (K := K) (C := C) x s T hR htb
  · exact hdec c

end coupling

/-- The experiment `ccaExp` after the pre-challenge phase, from the adversary state `st`. -/
@[expose]
noncomputable def ccaRest {m : Type → Type} [Monad m] [MonadLiftT ProbComp m]
    (coin : M → m R) (hk : M → m K) (dec : C → m (Option K)) (chal : m (C × K))
    (adv : IND_CCA_Adversary (uKEM pke prf)) (st : adv.State) : m Bool := do
  let b ← ($ᵗ Bool : ProbComp Bool)
  let (cStar, kReal) ← chal
  let kRand ← ($ᵗ K : ProbComp K)
  let b' ← simulateQ (ccaHandler coin hk fun c => if c = cStar then pure none else dec c)
    (adv.postChallenge st cStar (if b then kReal else kRand))
  return (b == b')

lemma ccaExp_eq_bind_ccaRest {m : Type → Type} [Monad m] [MonadLiftT ProbComp m] (pk : PK)
    (coin : M → m R) (hk : M → m K) (dec : C → m (Option K)) (chal : m (C × K))
    (adv : IND_CCA_Adversary (uKEM pke prf)) :
    ccaExp pk coin hk dec chal adv =
      simulateQ (ccaHandler coin hk dec) (adv.preChallenge pk) >>=
        ccaRest coin hk dec chal adv := rfl

section assembly

variable {pk : PK} {sk : SK} {g : M → R}

omit [DecidableEq C] [SampleableType R] in
lemma grows_jChal : Grows TouchSub (jChal (K := K) (C := C) pke pk g) := by
  unfold jChal encChal
  refine Grows.bind TouchSub.trans' (Grows.liftM TouchSub.refl _) fun msg => ?_
  refine Grows.bind TouchSub.trans' ?_ fun k => Grows.pure TouchSub.refl _
  refine Grows.seqRight (r := TouchSub) TouchSub.trans' ?_ (Grows.jointKeyRead TouchSub.refl _)
  exact Grows.jointLog fun l => fun _ h => List.mem_cons_of_mem _ h

lemma grows_postHandler (cStar : C) (t : (IND_CCA_oracleSpec (uKEM pke prf)).Domain) :
    Grows LogExt (ccaHandler (pke := pke) (prf := prf) (jCoin g) jKey
      (fun c => if c = cStar then pure none else jDec (K := K) pke pk sk g c) t) :=
  grows_handler pke g (fun c => Grows.ite _ (fun _ => Grows.pure LogExt.refl _)
    fun _ => grows_jDec pke pk sk g c) t

lemma grows_ccaRest (adv : IND_CCA_Adversary (uKEM pke prf)) (st : adv.State) :
    Grows TouchSub
      (ccaRest (jCoin g) jKey (jDec (K := K) pke pk sk g) (jChal pke pk g) adv st) := by
  unfold ccaRest
  refine Grows.bind TouchSub.trans' (Grows.liftM TouchSub.refl _) fun b => ?_
  refine Grows.bind TouchSub.trans' grows_jChal fun ck => ?_
  refine Grows.bind TouchSub.trans' (Grows.liftM TouchSub.refl _) fun kr => ?_
  refine Grows.bind TouchSub.trans' ?_ fun b' => Grows.pure TouchSub.refl _
  exact Grows.simulateQ TouchSub.refl TouchSub.trans'
    (fun t => (grows_postHandler ck.1 t).mono fun _ _ h => h.1) _

/-- The joint coupling of the experiments of `jointRun` and `freshKeyRun`. -/
lemma relTriple_jointExp_freshExp (adv : IND_CCA_Adversary (uKEM pke prf)) :
    RelTriple ((jointExp g pk sk adv).run ((∅, ∅), JointLog.empty))
      ((ccaExp (m := StateT (C →ₒ K).QueryCache ProbComp) pk (fun msg => pure (g msg))
        (fKey pke pk g) fDec (fChal pke pk g) adv).run ∅)
      (fun p₁ p₂ => (jointFlags pke pk sk g p₁.2.2).bad = true ∨ p₁.1 = p₂.1) := by
  have hJ : jointExp g pk sk adv =
      ccaExp pk (jCoin g) jKey (jDec pke pk sk g) (jChal pke pk g) adv := rfl
  have hR0 : JRel pke pk sk g ((∅, ∅), JointLog.empty) (∅ : (C →ₒ K).QueryCache) :=
    { key := by simp
      fb := by simp
      tbl := by simp
      cached := by simp
      fbValid := by simp
      hashed := by simp [JointLog.empty]
      decapsed := by simp [JointLog.empty] }
  rw [hJ, ccaExp_eq_bind_ccaRest, ccaExp_eq_bind_ccaRest, StateT.run_bind, StateT.run_bind]
  refine relTriple_bind (relTriple_simulateQ_run_until_bad _ _
    (fun s T => JRel pke pk sk g s T ∧ s.2.chal = none)
    (fun s => touchedBad pke pk sk g s.2.touched = true) _ ?_ ?_ _ _ (Or.inr ⟨hR0, rfl⟩)) ?_
  · rintro t s T ⟨hR, hc⟩ hnb
    have htb : touchedBad pke pk sk g s.2.touched = false := by simpa using hnb
    refine relTriple_post_mono (handler_step s T hR htb
      (fun c => jDec_step c s T hR htb (by simp [hc])) t) ?_
    rintro p₁ p₂ ⟨hch, hb | ⟨heq, hR'⟩⟩
    · left
      rw [jointFlags_bad_iff, hch, hc] at hb
      simpa using hb
    · exact Or.inr ⟨heq, hR', hch.trans hc⟩
  · intro t s hb z hz
    exact touchedBad_mono pke pk sk g
      ((grows_handler pke g (fun c => grows_jDec pke pk sk g c) t s z hz).1) hb
  rintro ⟨st₁, s₁⟩ ⟨st₂, T₁⟩ h₁
  rcases h₁ with hb | ⟨hst, hR, hc⟩
  · refine relTriple_of_forall_left fun z hz _ => Or.inl ?_
    rw [jointFlags_bad_iff]
    exact Or.inl (touchedBad_mono pke pk sk g (grows_ccaRest adv st₁ s₁ z hz) hb)
  dsimp only at hst
  subst hst
  dsimp only at hc hR
  unfold ccaRest
  rw [StateT.run_bind, StateT.run_bind]
  refine relTriple_bind (relTriple_liftM_run _ s₁ T₁
    (P := fun p q => p.1 = q.1 ∧ p.2 = s₁ ∧ q.2 = T₁) fun _ => ⟨rfl, rfl, rfl⟩) ?_
  rintro ⟨b, u⟩ ⟨b', v⟩ ⟨hb, hu, hv⟩
  dsimp only at hb hu hv ⊢
  subst hb hu hv
  rw [StateT.run_bind, StateT.run_bind]
  refine relTriple_bind (chal_step _ _ (Or.inr ⟨hR, hc⟩)) ?_
  rintro ⟨⟨c₁, k₁⟩, s₂⟩ ⟨⟨c₂, k₂⟩, T₂⟩ h₂
  dsimp only
  rcases h₂ with hbad | ⟨heq, hR₂, m, hm, hcm⟩
  · refine relTriple_of_forall_left fun z hz _ =>
      Or.inl (jointFlags_bad_of_logExt pk sk g ?_ hbad)
    exact (Grows.bind LogExt.trans' (Grows.liftM LogExt.refl _) fun kr =>
      Grows.bind LogExt.trans' (Grows.simulateQ LogExt.refl LogExt.trans'
        (fun t => grows_postHandler c₁ t) _) fun _ => Grows.pure LogExt.refl _) s₂ z hz
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  rw [StateT.run_bind, StateT.run_bind]
  refine relTriple_bind (relTriple_liftM_run _ s₂ T₂
    (P := fun p q => p.1 = q.1 ∧ p.2 = s₂ ∧ q.2 = T₂) fun _ => ⟨rfl, rfl, rfl⟩) ?_
  rintro ⟨kr, u⟩ ⟨kr', v⟩ ⟨hk, hu, hv⟩
  dsimp only at hk hu hv ⊢
  subst hk hu hv
  rw [StateT.run_bind, StateT.run_bind]
  refine relTriple_bind (relTriple_simulateQ_run_until_bad _ _
    (fun s T => JRel pke pk sk g s T ∧ ∃ m, s.2.chal = some m ∧ c₁ = pke.encrypt pk m (g m))
    (fun s => (jointFlags pke pk sk g s.2).bad = true) _ ?_ ?_ _ _
    (Or.inr ⟨hR₂, m, hm, hcm⟩)) ?_
  · rintro t s T ⟨hR, m', hm', hcm'⟩ hnb
    have htb : touchedBad pke pk sk g s.2.touched = false := by
      rw [jointFlags_bad_iff] at hnb
      simpa using (not_or.1 hnb).1
    refine relTriple_post_mono (handler_step s T hR htb (fun c => ?_) t) ?_
    · by_cases hcc : c = c₁
      · simp only [hcc, ite_true, StateT.run_pure]
        exact relTriple_pure_pure ⟨rfl, Or.inr ⟨rfl, hR⟩⟩
      · simp only [hcc, ite_false]
        refine jDec_step c s T hR htb fun m'' hm'' => ?_
        rw [hm'] at hm''
        cases hm''
        rw [← hcm']
        exact hcc
    · rintro p₁ p₂ ⟨hch, hb | ⟨heq, hR'⟩⟩
      · exact Or.inl hb
      · exact Or.inr ⟨heq, hR', m', hch.trans hm', hcm'⟩
  · intro t s hb z hz
    exact jointFlags_bad_of_logExt pk sk g (grows_postHandler c₁ t s z hz) hb
  rintro ⟨b₁, s₃⟩ ⟨b₂, T₃⟩ h₃
  simp only [StateT.run_pure]
  refine relTriple_pure_pure ?_
  rcases h₃ with h₃ | ⟨h₃, -⟩
  · exact Or.inl h₃
  · dsimp only at h₃ ⊢
    rw [h₃]
    exact Or.inr rfl

end assembly

/-- **Joint coupling.** The bit of game G1 and the bit of game G3 are within the probability of
the joint bad event in total variation.

Inside the shared draws of `g` and the keys, the experiments of `jointRun` and `freshKeyRun` are
coupled by `relTriple_jointExp_freshExp`, and
`OracleComp.ProgramLogic.Relational.measureETVDist_map_le_prEvent_of_relTriple` turns the coupling
into the distance bound. -/
theorem measureETVDist_jointRun_freshKeyRun [Fintype M]
    (adv : IND_CCA_Adversary (uKEM pke prf)) :
    measureETVDist (Prod.fst <$> jointRun adv) (freshKeyRun adv) ≤
      Pr{let z ← jointRun adv}[z.2.bad = true] := by
  rw [← id_map (freshKeyRun adv)]
  refine measureETVDist_map_le_prEvent_of_relTriple _ _ _ _ _ ?_
  have hJ : jointRun adv = ($ᵗ (M → R) : ProbComp (M → R)) >>= fun g =>
      pke.keygen >>= fun kp =>
        (jointExp g kp.1 kp.2 adv).run ((∅, ∅), JointLog.empty) >>= fun z =>
          (pure (z.1, jointFlags pke kp.1 kp.2 g z.2.2) : ProbComp (Bool × JointFlags)) := by
    simpa using map_jointRun_eq id adv
  rw [hJ]
  refine relTriple_bind (relTriple_refl _) fun g g' hg => ?_
  cases hg
  refine relTriple_bind (relTriple_refl _) fun kp kp' hkp => ?_
  cases hkp
  obtain ⟨pk, sk⟩ := kp
  change RelTriple _ ((freshExp g pk adv).run' ∅) _
  rw [StateT.run'_eq, map_eq_bind_pure_comp]
  exact relTriple_bind (relTriple_jointExp_freshExp adv) fun _ _ h => relTriple_pure_pure h

/-- The touched event of the joint run costs `δ` per touch, for at most
`qH₁ + qH₂ + qD₁ + qD₂ + 1` touches. -/
theorem prEvent_jointRun_touched_le [Fintype M] {δ : ℝ≥0∞} (hδ : pke.deltaCorrect δ)
    (adv : IND_CCA_Adversary (uKEM pke prf))
    {qH₁ qD₁ qH₂ qD₂ : ℕ} (hq : IND_CCA_MakesAtMostQueries adv qH₁ qD₁ qH₂ qD₂) :
    Pr{let z ← jointRun adv}[z.2.touched = true] ≤
      ((qH₁ + qH₂ + qD₁ + qD₂ + 1 : ℕ) : ℝ≥0∞) * δ := by
  rw [prEvent_jointRun_touched_eq]
  exact touched_bad_le hδ adv hq

end FujisakiOkamoto.UTransformSecurity

end
