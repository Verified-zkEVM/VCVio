/-
Copyright (c) 2026 Skas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skas
-/
module
public import VCVio.CryptoFoundations.FujisakiOkamoto.UTransform.HopSimulation
public import VCVio.CryptoFoundations.FujisakiOkamoto.UTransform.HashedIdent
/-!
# Transfer of the hashed event from `jointRun` to game G2

This file bounds the `hashed` event of the joint coupling, for `prEvent_jointRun_hashed_le` in
`HopChallenge`. The event `touched = false ∧ hashed = true` under `jointRun` is bounded by the
probability of the G2 event `hashedG2Run` (`HashedIdent`), where the challenge message `m*` is
drawn ahead.

The proof has two steps:

* `jointRun_evalDist_ord`: `jointRun` is equal in distribution to `jointRunOrd`, the same game with
  the draws of the keys, of `m*` and of the coins in the order of `hashedG2Trace`. This is a
  reordering of independent draws (`relTriple_bind_bind_swap_eqRel`).
* `jointRunOrd_relTriple`: the coupling of `jointRunOrd` with `hashedG2Trace`, with the joint bad
  event `touched` on the left. Outside it, `hashed` on the left gives the G2 event on the right.
-/
public section
open OracleComp OracleSpec ENNReal
open KEMScheme PRFScheme
open OracleComp.ProgramLogic.Relational
namespace FujisakiOkamoto.UTransformSecurity
variable {M PK SK R C KPRF K : Type}
  {pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C} {prf : PRFScheme KPRF C K}
/-- The challenge step of `ccaExp` with the challenge message `m` given: the ciphertext
`encrypt pk m (g m)` and the key read from `chalKey m c`. -/
@[expose]
noncomputable def encChalAt {m : Type → Type} [Monad m]
    (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C) (pk : PK) (g : M → R) (msg : M)
    (chalKey : M → C → m K) : m (C × K) := do
  let c := pke.encrypt pk msg (g msg)
  let k ← chalKey msg c
  return (c, k)
/-- The joint experiment for the keys `(pk, sk)`, the coin table `g` and the challenge step
`chal`: the game's bit and the flags of the final log. -/
@[expose]
noncomputable def jointFinish
    [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K]
    (adv : IND_CCA_Adversary (uKEM pke prf))
    (pk : PK) (sk : SK) (g : M → R) (chal : StateT (JointState M K C) ProbComp (C × K)) :
    ProbComp (Bool × JointFlags) := do
  let (b, s) ← (ccaExp (m := StateT (JointState M K C) ProbComp) pk
      (fun msg => jointLog (fun l => { l with touched := msg :: l.touched }) *> pure (g msg))
      (fun msg => jointLog (fun l =>
          { l with touched := msg :: l.touched, hashed := msg :: l.hashed }) *>
        jointKeyRead msg)
      (fun c => jointTouchDec pke sk c *>
        decapsOf pke g pk sk
          (fun msg => jointLog (fun l => { l with decapsed := msg :: l.decapsed }) *>
            jointKeyRead msg)
          jointFallback c)
      chal adv).run ((∅, ∅), JointLog.empty)
  pure (b, jointFlags pke pk sk g s.2)
/-- The challenge key of `jointRun`: marks the challenge message as touched and reads the key. -/
@[expose]
noncomputable def jointChalKey [DecidableEq M] [SampleableType K] :
    M → C → StateT (JointState M K C) ProbComp K := fun msg _ =>
  jointLog (fun l => { l with touched := msg :: l.touched, chal := some msg }) *>
    jointKeyRead msg
/-- `jointRun` with the draws in the order of `hashedG2Trace`: keys, then the challenge message
`m*`, then the coin table. The challenge message is fixed before the pre-challenge phase. -/
@[expose]
noncomputable def jointRunOrd
    [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K]
    [Fintype M] (adv : IND_CCA_Adversary (uKEM pke prf)) :
    ProbComp (Bool × JointFlags) := do
  let (pk, sk) ← pke.keygen
  let mStar ← ($ᵗ M : ProbComp M)
  let g ← ($ᵗ (M → R) : ProbComp (M → R))
  jointFinish adv pk sk g (encChalAt pke pk g mStar jointChalKey)
/-- Two draws commute past a prefix: the prefix, a Boolean draw and a uniform draw may be taken in
any order, the continuation seeing all three values. -/
lemma evalDistEq_prefix_draw_swap {α β γ : Type} (pre : ProbComp α) (V : ProbComp Bool)
    (U : ProbComp β) (G : α → Bool → β → ProbComp γ) :
    (pre >>= fun p => V >>= fun x => U >>= fun x1 => G p x x1) =ᵈ
      (U >>= fun x1 => pre >>= fun p => V >>= fun x => G p x x1) :=
  (EvalDistEq.bind_right pre fun p =>
    evalDistEq_of_relTriple_eqRel (relTriple_bind_bind_swap_eqRel (oa := V) (ob := U)
      (f := fun x x1 => G p x x1))).trans
    (evalDistEq_of_relTriple_eqRel (relTriple_bind_bind_swap_eqRel (oa := pre) (ob := U)
      (f := fun p x1 => V >>= fun x => G p x x1)))
/-- Two independent draws `Ug`, `K` and `Um` may be taken in any order, the continuation seeing
all three values. -/
lemma evalDistEq_draw_reorder {α κ β δ : Type} (Ug : ProbComp α) (K : ProbComp κ)
    (Um : ProbComp β) (F : α → κ → β → ProbComp δ) :
    (Ug >>= fun g => K >>= fun kp => Um >>= fun m => F g kp m) =ᵈ
      (K >>= fun kp => Um >>= fun m => Ug >>= fun g => F g kp m) :=
  (evalDistEq_of_relTriple_eqRel (relTriple_bind_bind_swap_eqRel (oa := Ug) (ob := K)
    (f := fun g kp => Um >>= fun m => F g kp m))).trans
    (EvalDistEq.bind_right K fun kp =>
      evalDistEq_of_relTriple_eqRel (relTriple_bind_bind_swap_eqRel (oa := Ug) (ob := Um)
        (f := fun g m => F g kp m)))
/-- Moving a uniform draw that does not depend on the state past a stateful computation. -/
lemma stateT_swap_liftM {σ α β γ : Type} (x : StateT σ ProbComp α) (U : ProbComp β)
    (k : α → β → StateT σ ProbComp γ) (s : σ) :
    RelTriple ((x >>= fun a => (liftM U : StateT σ ProbComp β) >>= fun b => k a b).run s)
      (((liftM U : StateT σ ProbComp β) >>= fun b => x >>= fun a => k a b).run s) (EqRel _) := by
  simp only [StateT.run_bind, StateT.run_liftM, bind_assoc, pure_bind]
  exact relTriple_bind_bind_swap_eqRel (oa := x.run s) (ob := U)
    (f := fun p b => (k p.1 b).run p.2)
/-- The challenge draw of `ccaExp` moved ahead of the pre-challenge phase. The run of an experiment
whose challenge first draws `b` equals the draw of `b` followed by the experiment with `b` fixed. -/
lemma ccaExp_chal_ahead
    [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K]
    {σ β : Type} (pk : PK) (coin : M → StateT σ ProbComp R)
    (hk : M → StateT σ ProbComp K) (dec : C → StateT σ ProbComp (Option K))
    (adv : IND_CCA_Adversary (uKEM pke prf)) (U : ProbComp β)
    (chal : β → StateT σ ProbComp (C × K)) (s : σ) :
    RelTriple
      ((ccaExp (m := StateT σ ProbComp) pk coin hk dec
        ((liftM U : StateT σ ProbComp β) >>= chal) adv).run s)
      ((U >>= fun b => (ccaExp (m := StateT σ ProbComp) pk coin hk dec (chal b) adv).run s))
      (EqRel _) := by
  unfold ccaExp
  simp only [StateT.run_bind, StateT.run_liftM, bind_assoc, pure_bind]
  refine relTriple_eqRel_of_evalDistEq ?_
  exact evalDistEq_prefix_draw_swap _ _ _ _
/-- The challenge message is drawn ahead of the pre-challenge phase in `jointFinish`. -/
lemma jointFinish_chal_ahead
    [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K]
    (adv : IND_CCA_Adversary (uKEM pke prf))
    (pk : PK) (sk : SK) (g : M → R) (ck : M → C → StateT (JointState M K C) ProbComp K) :
    jointFinish adv pk sk g (encChal pke pk g ck) =ᵈ
      ($ᵗ M : ProbComp M) >>= fun m => jointFinish adv pk sk g (encChalAt pke pk g m ck) := by
  have hc : encChal pke pk g ck =
      ((liftM ($ᵗ M : ProbComp M)) : StateT (JointState M K C) ProbComp M) >>= fun m =>
        encChalAt pke pk g m ck := rfl
  unfold jointFinish
  rw [hc, ← bind_assoc]
  refine evalDistEq_of_relTriple_eqRel (relTriple_bind (ccaExp_chal_ahead _ _ _ _ adv _ _ _) ?_)
  intro a b hab
  subst hab
  exact relTriple_refl _
/-- Reordering: `jointRun` and `jointRunOrd` are equal in distribution. The coin table and the
keys are independent draws, and `m*` is drawn inside the challenge step of `jointRun`; moving it
ahead of the pre-challenge phase is the second swap. -/
theorem jointRun_evalDist_ord
    [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K]
    [Fintype M] (adv : IND_CCA_Adversary (uKEM pke prf)) :
    jointRun adv =ᵈ jointRunOrd adv := by
  have hA : jointRun adv =ᵈ ($ᵗ (M → R) : ProbComp (M → R)) >>= fun g =>
      pke.keygen >>= fun kp => jointFinish adv kp.1 kp.2 g (encChal pke kp.1 g jointChalKey) :=
    EvalDistEq.refl _
  have hB : ($ᵗ (M → R) : ProbComp (M → R)) >>= (fun g =>
      pke.keygen >>= fun kp => jointFinish adv kp.1 kp.2 g (encChal pke kp.1 g jointChalKey)) =ᵈ
      ($ᵗ (M → R) : ProbComp (M → R)) >>= (fun g =>
      pke.keygen >>= fun kp => ($ᵗ M : ProbComp M) >>= fun m =>
        jointFinish adv kp.1 kp.2 g (encChalAt pke kp.1 g m jointChalKey)) :=
    EvalDistEq.bind_right _ fun g => EvalDistEq.bind_right _ fun kp =>
      jointFinish_chal_ahead adv kp.1 kp.2 g jointChalKey
  exact hA.trans (hB.trans (evalDistEq_draw_reorder ($ᵗ (M → R) : ProbComp (M → R))
    (pke.keygen) ($ᵗ M : ProbComp M)
    (fun g kp m => jointFinish adv kp.1 kp.2 g (encChalAt pke kp.1 g m jointChalKey))))
/-! ### The G2 side of the coupling -/

/-- The coin handler of `hashedG2Trace`: the coin is logged and read from `g`. -/
@[expose]
noncomputable def g2Coin (g : M → R) (x : M) : StateT (OwState M C K) ProbComp R := do
  g2Log x
  pure (g x)

/-- The hash handler of `hashedG2Trace`: the message is logged and its key is the lazy entry at its
ciphertext. -/
@[expose]
noncomputable def g2Key [DecidableEq C] [SampleableType K]
    (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C) (pk : PK) (g : M → R)
    (x : M) : StateT (OwState M C K) ProbComp K := do
  g2Log x
  g2Lazy ((C →ₒ K).randomOracle (pke.encrypt pk x (g x)))

/-- The decapsulation handler of `hashedG2Trace`: the key is the lazy entry at the ciphertext. -/
@[expose]
noncomputable def g2Dec [DecidableEq C] [SampleableType K]
    (c : C) : StateT (OwState M C K) ProbComp (Option K) :=
  some <$> g2Lazy ((C →ₒ K).randomOracle c)

lemma g2Lazy_run (X : StateT (C →ₒ K).QueryCache ProbComp K) (r : OwState M C K) :
    (g2Lazy X).run r = (fun p => (p.1, (p.2, r.2))) <$> X.run r.1 := rfl

/-- The invariant of the coupling: the left caches and joint log against the right G2 state. -/
structure G2Rel (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C) (pk : PK) (sk : SK)
    (g : M → R) (s : JointState M K C) (r : OwState M C K) : Prop where
  key : ∀ x k, s.1.1 x = some k → r.1 (pke.encrypt pk x (g x)) = some k
  fb : ∀ c k, s.1.2 c = some k → r.1 c = some k
  tbl : ∀ c k, r.1 c = some k →
    (∃ x, s.1.1 x = some k ∧ pke.encrypt pk x (g x) = c) ∨ s.1.2 c = some k
  cached : ∀ x k, s.1.1 x = some k → x ∈ s.2.touched
  fbValid : ∀ c k, s.1.2 c = some k → ∀ x, pke.decrypt sk c = some x → pke.encrypt pk x (g x) ≠ c
  hashed : ∀ x ∈ s.2.hashed, x ∈ s.2.touched
  log : ∀ x ∈ s.2.hashed, x ∈ r.2

section g2

variable {pk : PK} {sk : SK} {g : M → R}

lemma g2Rel_of_log {s : JointState M K C} {r : OwState M C K} (hR : G2Rel pke pk sk g s r)
    {l' : JointLog M} {r₂ : List M} (hl : ∀ y ∈ s.2.touched, y ∈ l'.touched)
    (hH : ∀ y ∈ l'.hashed, y ∈ l'.touched) (hlog : ∀ y ∈ l'.hashed, y ∈ r₂) :
    G2Rel pke pk sk g (s.1, l') (r.1, r₂) where
  key x k hx := hR.key x k hx
  fb c k hc := hR.fb c k hc
  tbl c k hc := hR.tbl c k hc
  cached x k hx := hl _ (hR.cached x k hx)
  fbValid := hR.fbValid
  hashed := hH
  log := hlog

lemma g2Rel_insertKey [DecidableEq M] [DecidableEq C]
    {s : JointState M K C} {r : OwState M C K} {r₂ : List M}
    (hR : G2Rel pke pk sk g s r)
    {x : M} {k : K} {l' : JointLog M} (hl : ∀ y ∈ s.2.touched, y ∈ l'.touched)
    (hx : x ∈ l'.touched) (hH : ∀ y ∈ l'.hashed, y ∈ l'.touched) (hlog : ∀ y ∈ l'.hashed, y ∈ r₂)
    (hs : s.1.1 x = none) (hT : r.1 (pke.encrypt pk x (g x)) = none) :
    G2Rel pke pk sk g ((s.1.1.cacheQuery x k, s.1.2), l')
      (r.1.cacheQuery (pke.encrypt pk x (g x)) k, r₂) where
  key y k' hy := by
    by_cases hyx : y = x
    · subst hyx
      rw [QueryCache.cacheQuery_self] at hy
      cases hy
      exact QueryCache.cacheQuery_self _ _ _
    · rw [QueryCache.cacheQuery_of_ne _ _ hyx] at hy
      have hT' := hR.key y k' hy
      have hne : pke.encrypt pk y (g y) ≠ pke.encrypt pk x (g x) := fun he => by
        rw [he, hT] at hT'
        cases hT'
      rw [QueryCache.cacheQuery_of_ne _ _ hne]
      exact hT'
  fb c k' hc := by
    by_cases hcx : c = pke.encrypt pk x (g x)
    · have h := hR.fb c k' hc
      rw [hcx, hT] at h
      cases h
    · rw [QueryCache.cacheQuery_of_ne _ _ hcx]
      exact hR.fb c k' hc
  tbl c k' hc := by
    by_cases hcx : c = pke.encrypt pk x (g x)
    · subst hcx
      rw [QueryCache.cacheQuery_self] at hc
      cases hc
      exact Or.inl ⟨x, QueryCache.cacheQuery_self _ _ _, rfl⟩
    · rw [QueryCache.cacheQuery_of_ne _ _ hcx] at hc
      rcases hR.tbl c k' hc with ⟨y, hy, he⟩ | hF
      · have hyx : y ≠ x := by
          rintro rfl
          rw [hs] at hy
          cases hy
        exact Or.inl ⟨y, by rw [QueryCache.cacheQuery_of_ne _ _ hyx]; exact hy, he⟩
      · exact Or.inr hF
  cached y k' hy := by
    by_cases hyx : y = x
    · subst hyx
      exact hx
    · rw [QueryCache.cacheQuery_of_ne _ _ hyx] at hy
      exact hl _ (hR.cached y k' hy)
  fbValid := hR.fbValid
  hashed := hH
  log := hlog

lemma g2Dec_run [DecidableEq C] [SampleableType K] (c : C) (r : OwState M C K) :
    (g2Dec c).run r = (fun p => (some p.1, (p.2, r.2))) <$> ((C →ₒ K).randomOracle c).run r.1 := by
  simp [g2Dec, StateT.run_map, g2Lazy_run, Functor.map_map]

lemma g2Key_run [DecidableEq C] [SampleableType K] (x : M) (r : OwState M C K) :
    (g2Key pke pk g x).run r =
      (fun p => (p.1, (p.2, r.2 ++ [x]))) <$>
        ((C →ₒ K).randomOracle (pke.encrypt pk x (g x))).run r.1 := by
  simp [g2Key, g2Log, g2Lazy_run]

lemma g2Coin_run (x : M) (r : OwState M C K) :
    (g2Coin g x).run r = pure (g x, (r.1, r.2 ++ [x])) := by
  simp [g2Coin, g2Log]

lemma g2Rel_insertFb [DecidableEq C]
    {s : JointState M K C} {r : OwState M C K} {r₂ : List M} {c : C} {k : K}
    {l' : JointLog M} (hR : G2Rel pke pk sk g s r) (hl : ∀ y ∈ s.2.touched, y ∈ l'.touched)
    (hH : ∀ y ∈ l'.hashed, y ∈ l'.touched) (hlog : ∀ y ∈ l'.hashed, y ∈ r₂)
    (hT : r.1 c = none)
    (hfb : ∀ x, pke.decrypt sk c = some x → pke.encrypt pk x (g x) ≠ c) :
    G2Rel pke pk sk g ((s.1.1, s.1.2.cacheQuery c k), l') (r.1.cacheQuery c k, r₂) := by
  refine
    { key := ?_, fb := ?_, tbl := ?_, cached := ?_, fbValid := ?_, hashed := ?_, log := ?_ }
  · intro x' k' hx'
    have hne : pke.encrypt pk x' (g x') ≠ c := by
      intro he
      have hcs := hR.key x' k' hx'
      rw [he, hT] at hcs
      cases hcs
    rw [QueryCache.cacheQuery_of_ne _ _ hne]
    exact hR.key x' k' hx'
  · intro c' k' hc'
    by_cases hcc : c' = c
    · subst hcc
      simpa using hc'
    · rw [QueryCache.cacheQuery_of_ne _ _ hcc] at hc'
      rw [QueryCache.cacheQuery_of_ne _ _ hcc]
      exact hR.fb c' k' hc'
  · intro c' k' hc'
    by_cases hcc : c' = c
    · subst hcc
      exact Or.inr (by simpa using hc')
    · rw [QueryCache.cacheQuery_of_ne _ _ hcc] at hc'
      rcases hR.tbl c' k' hc' with ⟨x', hx', he⟩ | h
      · exact Or.inl ⟨x', hx', he⟩
      · exact Or.inr (by rw [QueryCache.cacheQuery_of_ne _ _ hcc]; exact h)
  · exact fun x' k' hx' => hl x' (hR.cached x' k' hx')
  · intro c' k' hc' x' hx'
    by_cases hcc : c' = c
    · subst hcc
      exact hfb x' hx'
    · rw [QueryCache.cacheQuery_of_ne _ _ hcc] at hc'
      exact hR.fbValid c' k' hc' x' hx'
  · exact hH
  · exact hlog

lemma g2_tbl_none [DecidableEq M]
    {s : JointState M K C} {r : OwState M C K} (hR : G2Rel pke pk sk g s r)
    {L : JointLog M} (hl : ∀ y ∈ s.2.touched, y ∈ L.touched) {x : M} (hx : x ∈ L.touched)
    (hnb : touchedBad pke pk sk g L.touched = false) (hs : s.1.1 x = none) :
    r.1 (pke.encrypt pk x (g x)) = none := by
  rcases h : r.1 (pke.encrypt pk x (g x)) with _ | k'
  · rfl
  · exfalso
    have hxd := (touchedBad_eq_false_iff pke pk sk g L.touched).1 hnb x hx
    rcases hR.tbl _ k' h with ⟨y, hy, he⟩ | hF
    · have hyd := (touchedBad_eq_false_iff pke pk sk g L.touched).1 hnb y (hl y (hR.cached y k' hy))
      rw [he, hxd] at hyd
      obtain rfl := Option.some.inj hyd
      rw [hs] at hy
      cases hy
    · exact hR.fbValid _ k' hF x hxd rfl

lemma g2_fb_none {s : JointState M K C} {r : OwState M C K} (hR : G2Rel pke pk sk g s r)
    {L : JointLog M} (hl : ∀ y ∈ s.2.touched, y ∈ L.touched) {c : C}
    (hs : s.1.2 c = none) (hno : ∀ y ∈ L.touched, pke.encrypt pk y (g y) = c → False) :
    r.1 c = none := by
  rcases h : r.1 c with _ | k'
  · rfl
  · exfalso
    rcases hR.tbl c k' h with ⟨y, hy, he⟩ | hF
    · exact hno y (hl y (hR.cached y k' hy)) he
    · rw [hs] at hF
      cases hF

lemma g2_read_core [DecidableEq M] [DecidableEq C] [SampleableType K]
    {s : JointState M K C} {r : OwState M C K} (hR : G2Rel pke pk sk g s r)
    {L : JointLog M} {r₂ : List M} (hl : ∀ y ∈ s.2.touched, y ∈ L.touched) {x : M}
    (hx : x ∈ L.touched) (hH : ∀ y ∈ L.hashed, y ∈ L.touched) (hlog : ∀ y ∈ L.hashed, y ∈ r₂)
    (hnb : touchedBad pke pk sk g L.touched = false) :
    RelTriple (((M →ₒ K).randomOracle x).run s.1.1)
      (((C →ₒ K).randomOracle (pke.encrypt pk x (g x))).run r.1)
      (fun a b => a.1 = b.1 ∧ G2Rel pke pk sk g ((a.2, s.1.2), L) (b.2, r₂)) := by
  have hc : s.1.1 x = r.1 (pke.encrypt pk x (g x)) := by
    rcases h : s.1.1 x with _ | k
    · exact (g2_tbl_none hR hl hx hnb h).symm
    · exact (hR.key x k h).symm
  have h := relTriple_map_randomOracle (D₁ := M) (D₂ := C) x (pke.encrypt pk x (g x))
    s.1.1 r.1 id id
    (P := fun a b => a.1 = b.1 ∧ G2Rel pke pk sk g ((a.2, s.1.2), L) (b.2, r₂)) hc
    (fun hnone k => ⟨rfl, g2Rel_insertKey hR hl hx hH hlog hnone (g2_tbl_none hR hl hx hnb hnone)⟩)
    (fun k _ => ⟨rfl, g2Rel_of_log hR hl hH hlog⟩)
  simp only [id_map] at h
  exact h

lemma g2_fb_core [DecidableEq C] [SampleableType K]
    {s : JointState M K C} {r : OwState M C K} (hR : G2Rel pke pk sk g s r)
    {L : JointLog M} {r₂ : List M} (hl : ∀ y ∈ s.2.touched, y ∈ L.touched) {c : C}
    (hH : ∀ y ∈ L.hashed, y ∈ L.touched) (hlog : ∀ y ∈ L.hashed, y ∈ r₂)
    (hfb : ∀ x, pke.decrypt sk c = some x → pke.encrypt pk x (g x) ≠ c)
    (hno : ∀ y ∈ L.touched, pke.encrypt pk y (g y) = c → False) :
    RelTriple (((C →ₒ K).randomOracle c).run s.1.2)
      (((C →ₒ K).randomOracle c).run r.1)
      (fun a b => a.1 = b.1 ∧ G2Rel pke pk sk g ((s.1.1, a.2), L) (b.2, r₂)) := by
  have hc : s.1.2 c = r.1 c := by
    rcases h : s.1.2 c with _ | k
    · exact (g2_fb_none hR hl h hno).symm
    · exact (hR.fb c k h).symm
  have h := relTriple_map_randomOracle (D₁ := C) (D₂ := C) c c s.1.2 r.1 id id
    (P := fun a b => a.1 = b.1 ∧ G2Rel pke pk sk g ((s.1.1, a.2), L) (b.2, r₂)) hc
    (fun hnone k => ⟨rfl, g2Rel_insertFb hR hl hH hlog (g2_fb_none hR hl hnone hno) hfb⟩)
    (fun k _ => ⟨rfl, g2Rel_of_log hR hl hH hlog⟩)
  simp only [id_map] at h
  exact h

/-- Step postcondition for the G2 coupling: same shape as `StepPost`. -/
@[expose]
def G2Post [DecidableEq M]
    (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C) (pk : PK) (sk : SK) (g : M → R)
    (s : JointState M K C) {α : Type} (p₁ : α × JointState M K C) (p₂ : α × OwState M C K) :
    Prop :=
  p₁.2.2.chal = s.2.chal ∧
    (touchedBad pke pk sk g p₁.2.2.touched = true ∨ (p₁.1 = p₂.1 ∧ G2Rel pke pk sk g p₁.2 p₂.2))

lemma g2_coin_step [DecidableEq M] (x : M) (s : JointState M K C) (r : OwState M C K)
    (hR : G2Rel pke pk sk g s r) :
    RelTriple ((jCoin g x).run s) ((g2Coin g x).run r) (G2Post pke pk sk g s) := by
  rw [jCoin_run, g2Coin_run]
  refine relTriple_pure_pure ⟨rfl, Or.inr ⟨rfl, ?_⟩⟩
  exact g2Rel_of_log hR (fun y hy => List.mem_cons_of_mem _ hy)
    (fun y hy => List.mem_cons_of_mem _ (hR.hashed y hy))
    (fun y hy => List.mem_append_left _ (hR.log y hy))

lemma g2_key_step [DecidableEq M] [DecidableEq C] [SampleableType K]
    (x : M) (s : JointState M K C) (r : OwState M C K)
    (hR : G2Rel pke pk sk g s r) (_htb : touchedBad pke pk sk g s.2.touched = false) :
    RelTriple ((jKey x).run s) ((g2Key pke pk g x).run r) (G2Post pke pk sk g s) := by
  rw [jKey_run, g2Key_run]
  by_cases hbad : touchedBad pke pk sk g (x :: s.2.touched) = true
  · exact relTriple_map_left_of_forall _ fun _ _ => ⟨rfl, Or.inl hbad⟩
  · have hnb : touchedBad pke pk sk g (x :: s.2.touched) = false := by simpa using hbad
    have hH : ∀ y ∈ x :: s.2.hashed, y ∈ x :: s.2.touched := fun y hy => by
      rcases List.mem_cons.1 hy with rfl | hy
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hR.hashed y hy)
    have hlog : ∀ y ∈ x :: s.2.hashed, y ∈ r.2 ++ [x] := fun y hy => by
      rcases List.mem_cons.1 hy with rfl | hy
      · exact List.mem_append_right _ (List.mem_singleton.2 rfl)
      · exact List.mem_append_left _ (hR.log y hy)
    have hcore := g2_read_core
      (L := { s.2 with touched := x :: s.2.touched, hashed := x :: s.2.hashed })
      (r₂ := r.2 ++ [x]) hR
      (fun y hy => List.mem_cons_of_mem _ hy) List.mem_cons_self hH hlog hnb
    exact relTriple_map (relTriple_post_mono hcore fun a b hab =>
      ⟨rfl, Or.inr ⟨hab.1, hab.2⟩⟩)

lemma g2_dec_step [DecidableEq M] [DecidableEq C] [SampleableType K]
    (c : C) (s : JointState M K C) (r : OwState M C K)
    (hR : G2Rel pke pk sk g s r) (htb : touchedBad pke pk sk g s.2.touched = false) :
    RelTriple ((jDec pke pk sk g c).run s) ((g2Dec c).run r) (G2Post pke pk sk g s) := by
  rw [g2Dec_run]
  rcases hd : pke.decrypt sk c with _ | x
  · rw [jDec_run_none pke pk sk g hd]
    have hno : ∀ y ∈ s.2.touched, pke.encrypt pk y (g y) = c → False := by
      intro y hy he
      have hyd := (touchedBad_eq_false_iff pke pk sk g s.2.touched).1 htb y hy
      rw [he, hd] at hyd
      cases hyd
    have hfb : ∀ x', pke.decrypt sk c = some x' → pke.encrypt pk x' (g x') ≠ c := by
      intro x' hx'
      rw [hd] at hx'
      cases hx'
    have hcore := g2_fb_core (L := s.2) (r₂ := r.2) hR (fun y hy => hy)
      (fun y hy => hR.hashed y hy) (fun y hy => hR.log y hy) hfb hno
    exact relTriple_map (relTriple_post_mono hcore fun a b hab =>
      ⟨rfl, Or.inr ⟨congrArg some hab.1, hab.2⟩⟩)
  · by_cases hcx : pke.encrypt pk x (g x) = c
    · subst hcx
      rw [jDec_run_valid pke pk sk g hd rfl s]
      by_cases hbad : touchedBad pke pk sk g (x :: s.2.touched) = true
      · exact relTriple_map_left_of_forall _ fun _ _ => ⟨rfl, Or.inl hbad⟩
      · have hnb : touchedBad pke pk sk g (x :: s.2.touched) = false := by simpa using hbad
        have hcore := g2_read_core
          (L := { s.2 with touched := x :: s.2.touched, decapsed := x :: s.2.decapsed })
          (r₂ := r.2) hR
          (fun y hy => List.mem_cons_of_mem _ hy) List.mem_cons_self
          (fun y hy => List.mem_cons_of_mem _ (hR.hashed y hy)) (fun y hy => hR.log y hy) hnb
        exact relTriple_map (relTriple_post_mono hcore fun a b hab =>
          ⟨rfl, Or.inr ⟨congrArg some hab.1, hab.2⟩⟩)
    · rw [jDec_run_invalid pke pk sk g hd hcx s]
      by_cases hbad : touchedBad pke pk sk g (x :: s.2.touched) = true
      · exact relTriple_map_left_of_forall _ fun _ _ => ⟨rfl, Or.inl hbad⟩
      · have hnb : touchedBad pke pk sk g (x :: s.2.touched) = false := by simpa using hbad
        have hno : ∀ y ∈ x :: s.2.touched, pke.encrypt pk y (g y) = c → False := by
          intro y hy he
          have hyd := (touchedBad_eq_false_iff pke pk sk g _).1 hnb y hy
          rw [he, hd] at hyd
          obtain rfl := Option.some.inj hyd
          exact hcx he
        have hfb : ∀ x', pke.decrypt sk c = some x' → pke.encrypt pk x' (g x') ≠ c := by
          intro x' hx'
          rw [hd] at hx'
          obtain rfl := Option.some.inj hx'
          exact hcx
        have hcore := g2_fb_core (L := { s.2 with touched := x :: s.2.touched }) (r₂ := r.2) hR
          (fun y hy => List.mem_cons_of_mem _ hy)
          (fun y hy => List.mem_cons_of_mem _ (hR.hashed y hy)) (fun y hy => hR.log y hy) hfb hno
        exact relTriple_map (relTriple_post_mono hcore fun a b hab =>
          ⟨rfl, Or.inr ⟨congrArg some hab.1, hab.2⟩⟩)
lemma g2_chal_step [DecidableEq M] [DecidableEq C] [SampleableType K]
    (mStar : M) (s : JointState M K C) (r : OwState M C K)
    (hR : G2Rel pke pk sk g s r) :
    RelTriple ((encChalAt pke pk g mStar jointChalKey).run s)
      ((do
          let k ← g2Lazy ((C →ₒ K).randomOracle (pke.encrypt pk mStar (g mStar)))
          return (pke.encrypt pk mStar (g mStar), k) :
        StateT (OwState M C K) ProbComp (C × K)).run r)
      (fun p₁ p₂ => p₁.2.2.chal = some mStar ∧
        (touchedBad pke pk sk g p₁.2.2.touched = true ∨
          (p₁.1 = p₂.1 ∧ G2Rel pke pk sk g p₁.2 p₂.2))) := by
  simp only [encChalAt, jointChalKey, StateT.run_bind, StateT.run_pure]
  simp only [jointLog_keyRead_run, g2Lazy_run, bind_pure_comp, Functor.map_map]
  by_cases hbad : touchedBad pke pk sk g (mStar :: s.2.touched) = true
  · exact relTriple_map_left_of_forall _ fun _ _ => ⟨rfl, Or.inl hbad⟩
  · have hnb : touchedBad pke pk sk g (mStar :: s.2.touched) = false := by simpa using hbad
    have hcore := g2_read_core
      (L := { s.2 with touched := mStar :: s.2.touched, chal := some mStar })
      (r₂ := r.2) hR (fun y hy => List.mem_cons_of_mem _ hy) List.mem_cons_self
      (fun y hy => List.mem_cons_of_mem _ (hR.hashed y hy)) (fun y hy => hR.log y hy) hnb
    exact relTriple_map (relTriple_post_mono hcore fun a b hab =>
      ⟨rfl, Or.inr ⟨by rw [hab.1], hab.2⟩⟩)

lemma g2Rel_init [SampleableType M] : G2Rel pke pk sk g ((∅, ∅), JointLog.empty)
    ((∅ : (C →ₒ K).QueryCache), ([] : List M)) :=
  { key := by simp
    fb := by simp
    tbl := by simp
    cached := by simp
    fbValid := by simp
    hashed := by simp [JointLog.empty]
    log := by simp [JointLog.empty] }

lemma grows_encChalAt [DecidableEq M] [SampleableType K] (mStar : M) :
    Grows TouchSub (encChalAt pke pk g mStar (jointChalKey (K := K))) := by
  unfold encChalAt jointChalKey
  dsimp only
  refine Grows.bind TouchSub.trans' ?_ fun k => Grows.pure TouchSub.refl _
  refine Grows.seqRight (r := TouchSub) TouchSub.trans' ?_ (Grows.jointKeyRead TouchSub.refl _)
  exact Grows.jointLog fun l => fun _ h => List.mem_cons_of_mem _ h

lemma grows_ccaRestAt
    [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K]
    (mStar : M) (adv : IND_CCA_Adversary (uKEM pke prf)) (st : adv.State) :
    Grows TouchSub
      (ccaRest (jCoin g) jKey (jDec (K := K) pke pk sk g) (encChalAt pke pk g mStar jointChalKey)
        adv st) := by
  unfold ccaRest
  refine Grows.bind TouchSub.trans' (Grows.liftM TouchSub.refl _) fun b => ?_
  refine Grows.bind TouchSub.trans' (grows_encChalAt mStar) fun ck => ?_
  refine Grows.bind TouchSub.trans' (Grows.liftM TouchSub.refl _) fun kr => ?_
  refine Grows.bind TouchSub.trans' ?_ fun b' => Grows.pure TouchSub.refl _
  exact Grows.simulateQ TouchSub.refl TouchSub.trans'
    (fun t => (grows_postHandler ck.1 t).mono fun _ _ h => h.1) _

lemma g2_handler_step
    [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K]
    (s : JointState M K C) (r : OwState M C K)
    (hR : G2Rel pke pk sk g s r) (htb : touchedBad pke pk sk g s.2.touched = false)
    {dec₁ : C → StateT (JointState M K C) ProbComp (Option K)}
    {dec₂ : C → StateT (OwState M C K) ProbComp (Option K)}
    (hdec : ∀ c, RelTriple ((dec₁ c).run s) ((dec₂ c).run r) (G2Post pke pk sk g s))
    (t : (IND_CCA_oracleSpec (uKEM pke prf)).Domain) :
    RelTriple ((ccaHandler (pke := pke) (prf := prf) (jCoin g) jKey dec₁ t).run s)
      ((ccaHandler (pke := pke) (prf := prf) (g2Coin g) (g2Key pke pk g) dec₂ t).run r)
      (G2Post pke pk sk g s) := by
  rcases t with (n | x | x) | c
  · exact relTriple_liftM_run _ s r fun _ => ⟨rfl, Or.inr ⟨rfl, hR⟩⟩
  · exact g2_coin_step (pke := pke) (pk := pk) (sk := sk) (g := g) x s r hR
  · exact g2_key_step x s r hR htb
  · exact hdec c

/-- The challenge phase of the joint run against the G2 trace, from the pre-challenge state.
The outcomes agree up to the touched event, or the joint and G2 states stay related with the
challenge message logged. -/
lemma relTriple_ccaG2
    [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K]
    (adv : IND_CCA_Adversary (uKEM pke prf)) (mStar : M) :
    RelTriple
      ((ccaExp (m := StateT (JointState M K C) ProbComp) pk (jCoin g) jKey
          (jDec pke pk sk g) (encChalAt pke pk g mStar jointChalKey) adv).run
        ((∅, ∅), JointLog.empty))
      ((ccaExp (m := StateT (OwState M C K) ProbComp) pk (g2Coin g) (g2Key pke pk g) g2Dec
          (do
            let k ← g2Lazy ((C →ₒ K).randomOracle (pke.encrypt pk mStar (g mStar)))
            return (pke.encrypt pk mStar (g mStar), k) :
            StateT (OwState M C K) ProbComp (C × K)) adv).run
        ((∅ : (C →ₒ K).QueryCache), ([] : List M)))
      (fun p₁ p₂ => touchedBad pke pk sk g p₁.2.2.touched = true ∨
        (p₁.1 = p₂.1 ∧ G2Rel pke pk sk g p₁.2 p₂.2 ∧ p₁.2.2.chal = some mStar)) := by
  rw [ccaExp_eq_bind_ccaRest, ccaExp_eq_bind_ccaRest, StateT.run_bind, StateT.run_bind]
  refine relTriple_bind (relTriple_simulateQ_run_until_bad _ _
    (fun s T => G2Rel pke pk sk g s T ∧ s.2.chal = none)
    (fun s => touchedBad pke pk sk g s.2.touched = true) _ ?_ ?_ _ _
    (Or.inr ⟨g2Rel_init, rfl⟩)) ?_
  · rintro t s T ⟨hR, hc⟩ hnb
    have htb : touchedBad pke pk sk g s.2.touched = false := by simpa using hnb
    refine relTriple_post_mono (g2_handler_step s T hR htb
      (fun c => g2_dec_step c s T hR htb) t) ?_
    rintro p₁ p₂ ⟨hch, hb | ⟨heq, hR'⟩⟩
    · exact Or.inl hb
    · exact Or.inr ⟨heq, hR', hch.trans hc⟩
  · intro t s hb z hz
    exact touchedBad_mono pke pk sk g
      ((grows_handler pke g (fun c => grows_jDec pke pk sk g c) t s z hz).1) hb
  rintro ⟨st₁, s₁⟩ ⟨st₂, T₁⟩ h₁
  rcases h₁ with hb | ⟨hst, hR, hc⟩
  · refine relTriple_of_forall_left fun z hz _ => Or.inl ?_
    exact touchedBad_mono pke pk sk g (grows_ccaRestAt mStar adv st₁ s₁ z hz) hb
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
  refine relTriple_bind (g2_chal_step mStar u v hR) ?_
  rintro ⟨⟨c₁, k₁⟩, s₂⟩ ⟨⟨c₂, k₂⟩, T₂⟩ h₂
  dsimp only at h₂
  obtain ⟨hch, h₂⟩ := h₂
  rcases h₂ with hbad | ⟨heq, hR₂⟩
  · refine relTriple_of_forall_left fun z hz _ => Or.inl (touchedBad_mono pke pk sk g ?_ hbad)
    exact (Grows.bind TouchSub.trans' (Grows.liftM TouchSub.refl _) fun kr =>
      Grows.bind TouchSub.trans' (Grows.simulateQ TouchSub.refl TouchSub.trans'
        (fun t => (grows_postHandler c₁ t).mono fun _ _ h => h.1) _) fun _ =>
        Grows.pure TouchSub.refl _) s₂ z hz
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  rw [StateT.run_bind, StateT.run_bind]
  refine relTriple_bind (relTriple_liftM_run _ s₂ T₂
    (P := fun p q => p.1 = q.1 ∧ p.2 = s₂ ∧ q.2 = T₂) fun _ => ⟨rfl, rfl, rfl⟩) ?_
  rintro ⟨kr, u⟩ ⟨kr', v⟩ ⟨hk, hu, hv⟩
  dsimp only at hk hu hv ⊢
  subst hk hu hv
  rw [StateT.run_bind, StateT.run_bind]
  refine relTriple_bind (relTriple_simulateQ_run_until_bad _ _
    (fun s T => G2Rel pke pk sk g s T ∧ s.2.chal = some mStar)
    (fun s => touchedBad pke pk sk g s.2.touched = true) _ ?_ ?_ _ _
    (Or.inr ⟨hR₂, hch⟩)) ?_
  · rintro t s T ⟨hR', hc'⟩ hnb
    have htb : touchedBad pke pk sk g s.2.touched = false := by simpa using hnb
    refine relTriple_post_mono (g2_handler_step s T hR' htb (fun c => ?_) t) ?_
    · by_cases hcc : c = c₁
      · simp only [hcc, ite_true, StateT.run_pure]
        exact relTriple_pure_pure ⟨rfl, Or.inr ⟨rfl, hR'⟩⟩
      · simp only [hcc, ite_false]
        exact g2_dec_step c s T hR' htb
    · rintro p₁ p₂ ⟨hch', hb | ⟨heq, hR''⟩⟩
      · exact Or.inl hb
      · exact Or.inr ⟨heq, hR'', hch'.trans hc'⟩
  · intro t s hb z hz
    exact touchedBad_mono pke pk sk g ((grows_postHandler c₁ t s z hz).1) hb
  rintro ⟨b₁, s₃⟩ ⟨b₂, T₃⟩ h₃
  simp only [StateT.run_pure]
  refine relTriple_pure_pure ?_
  rcases h₃ with h₃ | ⟨h₃, hR₃, hch₃⟩
  · exact Or.inl h₃
  · exact Or.inr ⟨by simp only [show b₁ = b₂ from h₃], hR₃, hch₃⟩

end g2

/-- The coupling of `jointRunOrd` with the G2 trace. Outside the touched event of the left run,
the hashed event of the left run gives the G2 event of the right run. -/
theorem jointRunOrd_relTriple
    [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K]
    [Fintype M] (adv : IND_CCA_Adversary (uKEM pke prf)) :
    RelTriple (jointRunOrd adv) (hashedG2Trace (pke := pke) (prf := prf) adv)
      (fun a z => a.2.touched = true ∨
        (a.2.hashed = true → z.1 ∈ z.2.2.1 ∧ z.2.1 = true)) := by
  unfold jointRunOrd hashedG2Trace
  refine relTriple_bind (relTriple_refl _) ?_
  rintro ⟨pk, sk⟩ _ rfl
  refine relTriple_bind (relTriple_refl _) ?_
  rintro mStar _ rfl
  refine relTriple_bind (relTriple_refl _) ?_
  rintro g _ rfl
  unfold jointFinish
  dsimp only
  refine relTriple_bind (relTriple_ccaG2 (pke := pke) (pk := pk) (sk := sk) (g := g) adv mStar) ?_
  rintro ⟨b₁, s₁⟩ ⟨b₂, s₂⟩ h
  dsimp only at h ⊢
  rcases h with hb | ⟨-, hR, hch⟩
  · exact relTriple_pure_pure (Or.inl hb)
  · by_cases htb : touchedBad pke pk sk g s₁.2.touched = true
    · exact relTriple_pure_pure (Or.inl htb)
    · have htb' : touchedBad pke pk sk g s₁.2.touched = false := by simpa using htb
      refine relTriple_pure_pure (Or.inr fun hh => ?_)
      have hm : mStar ∈ s₁.2.hashed := by
        simp only [jointFlags, hch, decide_eq_true_eq] at hh
        exact hh
      exact ⟨hR.log mStar hm, decide_eq_true
        ((touchedBad_eq_false_iff pke pk sk g s₁.2.touched).1 htb' mStar (hR.hashed mStar hm))⟩

/-- The transfer bound. Consider the event of `jointRun` that no touched message decrypts
incorrectly and the challenge message is key-queried. It is at most the G2 event `hashedG2Run`:
the challenge message is hash-queried and decrypts correctly. -/
theorem hashed_transfer
    [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K]
    [Fintype M] (adv : IND_CCA_Adversary (uKEM pke prf)) :
    Pr{let z ← jointRun adv}[z.2.touched = false ∧ z.2.hashed = true] ≤
      Pr{let b ← hashedG2Run adv}[b = true] := by
  have hR : RelTriple (jointRun adv) (hashedG2Trace (pke := pke) (prf := prf) adv)
      (fun a z => a.2.touched = true ∨
        (a.2.hashed = true → z.1 ∈ z.2.2.1 ∧ z.2.1 = true)) :=
    relTriple_of_evalDistEq_left (jointRun_evalDist_ord adv) (jointRunOrd_relTriple adv)
  have hB : RelTriple (jointRun adv) (hashedG2Run (pke := pke) (prf := prf) adv)
      (fun a b => a.2.touched = true ∨ (a.2.hashed = true → b = true)) := by
    have h2 := relTriple_map (f := id)
      (g := fun z : M × Bool × List M × Option M => decide (z.1 ∈ z.2.2.1 ∧ z.2.1 = true))
      (R := fun a b => a.2.touched = true ∨ (a.2.hashed = true → b = true))
      (relTriple_post_mono hR fun a z h => by
        rcases h with h | h
        · exact Or.inl h
        · exact Or.inr fun hh => by simpa using h hh)
    rw [id_map] at h2
    exact h2
  refine prEvent_le_of_relTriple hB ?_
  rintro a b hRab ⟨htb, hh⟩
  rcases hRab with h | h
  · rw [h] at htb
    cases htb
  · exact h hh
end FujisakiOkamoto.UTransformSecurity
