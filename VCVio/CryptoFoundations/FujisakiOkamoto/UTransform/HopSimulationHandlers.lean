/-
Copyright (c) 2026 Skas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skas
-/

module

public import VCVio.CryptoFoundations.FujisakiOkamoto.UTransform.SimBad
public import VCVio.CryptoFoundations.FujisakiOkamoto.UTransform.LazyGames
public import VCVio.ProgramLogic.Relational.SimulateQ.UntilBadCoupling

/-!
# Handlers and projections for the joint coupling of the implicit-rejection U-transform

This file defines the oracle handlers of the joint run and of game G3, and the monad morphisms
that move the computations between state types. It also defines the projections of the joint
state and the key table as an oracle. These are the building blocks of the joint coupling in
`HopSimulation`.
-/

public section

open OracleComp OracleSpec ENNReal MeasureTheory
open KEMScheme PRFScheme
open OracleComp.ProgramLogic.Relational

namespace FujisakiOkamoto.UTransformSecurity

variable {M PK SK R C KPRF K : Type}
  {pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C} {prf : PRFScheme KPRF C K}

/-- Logs of the joint run, most recent first. -/
structure JointLog (M : Type) where
  /-- Messages whose coins were read: coin and key queries, decrypted decapsulation queries, and
  the challenge message. These are the touches of `loggedFallbackRun`. -/
  touched : List M
  /-- Messages queried to the key oracle. -/
  hashed : List M
  /-- Messages whose key `h x` a valid decapsulation returned. -/
  decapsed : List M
  /-- The challenge message, once drawn. -/
  chal : Option M

/-- The empty log. -/
@[expose]
def JointLog.empty : JointLog M := ⟨[], [], [], none⟩

/-- State of the joint run: the lazy key cache `h`, the lazy fallback cache on ciphertexts, and
the logs. -/
abbrev JointState (M K C : Type) :=
  ((M →ₒ K).QueryCache × (C →ₒ K).QueryCache) × JointLog M

/-- Updates the logs of the joint run. -/
@[expose]
def jointLog (f : JointLog M → JointLog M) : StateT (JointState M K C) ProbComp Unit :=
  fun s => pure ((), (s.1, f s.2))

/-- Lazy read of the key table `h` at `msg`. -/
@[expose]
noncomputable def jointKeyRead [DecidableEq M] [SampleableType K]
    (msg : M) : StateT (JointState M K C) ProbComp K := fun s => do
  let (k, hc) ← ((M →ₒ K).randomOracle msg).run s.1.1
  pure (k, ((hc, s.1.2), s.2))

/-- Lazy read of the rejection fallback at `c`. -/
@[expose]
noncomputable def jointFallback [DecidableEq C] [SampleableType K]
    (c : C) : StateT (JointState M K C) ProbComp K := fun s => do
  let (k, fc) ← ((C →ₒ K).randomOracle c).run s.1.2
  pure (k, ((s.1.1, fc), s.2))

/-- Decrypts `c` under `sk` and records the recovered message, if any, as touched. -/
@[expose]
def jointTouchDec (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C) (sk : SK) (c : C) :
    StateT (JointState M K C) ProbComp Unit :=
  match pke.decrypt sk c with
  | some msg => jointLog fun l => { l with touched := msg :: l.touched }
  | none => pure ()

/-- The three bad events of the joint run. -/
structure JointFlags where
  /-- A touched message fails to decrypt under its coins. -/
  touched : Bool
  /-- The challenge message was queried to the key oracle. -/
  hashed : Bool
  /-- A valid decapsulation returned the key of the challenge message. -/
  decapsed : Bool

/-- The joint bad event: one of the three flags is raised. -/
@[expose]
def JointFlags.bad (f : JointFlags) : Bool := f.touched || f.hashed || f.decapsed

/-- The flags of a final log under the keys `(pk, sk)` and the coin table `g`. -/
@[expose]
def jointFlags [DecidableEq M]
    (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C) (pk : PK) (sk : SK)
    (g : M → R) (l : JointLog M) : JointFlags where
  touched := touchedBad pke pk sk g l.touched
  hashed := match l.chal with
    | some mStar => decide (mStar ∈ l.hashed)
    | none => false
  decapsed := match l.chal with
    | some mStar => decide (mStar ∈ l.decapsed)
    | none => false

/-- Game G1 with the key table `h` and the fallback lazy, the coin table `g` eager, and the logs of
`JointLog`. It returns the game's bit and the flags of the final log. -/
@[expose]
noncomputable def jointRun
    [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K]
    [Fintype M] (adv : IND_CCA_Adversary (uKEM pke prf)) :
    ProbComp (Bool × JointFlags) := do
  let g ← $ᵗ (M → R)
  let (pk, sk) ← pke.keygen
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
      (encChal pke pk g fun msg _ =>
        jointLog (fun l => { l with touched := msg :: l.touched, chal := some msg }) *>
          jointKeyRead msg) adv).run ((∅, ∅), JointLog.empty)
  pure (b, jointFlags pke pk sk g s.2)

/-! ### The handlers of the joint run and of game G3 -/

section handlers

variable (pke) (pk : PK) (sk : SK) (g : M → R)

/-- The coin oracle of `jointRun`: it records the message as touched. -/
@[expose]
noncomputable def jCoin (x : M) : StateT (JointState M K C) ProbComp R :=
  jointLog (fun l => { l with touched := x :: l.touched }) *> pure (g x)

/-- The key oracle of `jointRun`: it records the message as touched and hashed, and reads the lazy
key table. -/
@[expose]
noncomputable def jKey [DecidableEq M] [SampleableType K]
    (x : M) : StateT (JointState M K C) ProbComp K :=
  jointLog (fun l => { l with touched := x :: l.touched, hashed := x :: l.hashed }) *>
    jointKeyRead x

/-- The decapsulation oracle of `jointRun`: it records the decrypted message as touched, and a
valid decapsulation records its message as decapsulated. -/
@[expose]
noncomputable def jDec [DecidableEq M] [DecidableEq C] [SampleableType K]
    (c : C) : StateT (JointState M K C) ProbComp (Option K) :=
  jointTouchDec pke sk c *>
    decapsOf pke g pk sk
      (fun x => jointLog (fun l => { l with decapsed := x :: l.decapsed }) *> jointKeyRead x)
      jointFallback c

/-- The challenge of `jointRun`: it records the challenge message as touched and as the
challenge, and reads its key from the lazy key table. -/
@[expose]
noncomputable def jChal [DecidableEq M] [SampleableType M] [SampleableType K] :
    StateT (JointState M K C) ProbComp (C × K) :=
  encChal pke pk g fun msg _ =>
    jointLog (fun l => { l with touched := msg :: l.touched, chal := some msg }) *>
      jointKeyRead msg

/-- The key oracle of game G3: the table `T` at the ciphertext of the message. -/
@[expose]
noncomputable def fKey [DecidableEq C] [SampleableType K]
    (x : M) : StateT (C →ₒ K).QueryCache ProbComp K :=
  (C →ₒ K).randomOracle (pke.encrypt pk x (g x))

/-- The decapsulation oracle of game G3: the table `T` at the ciphertext. -/
@[expose]
noncomputable def fDec [DecidableEq C] [SampleableType K]
    (c : C) : StateT (C →ₒ K).QueryCache ProbComp (Option K) :=
  some <$> (C →ₒ K).randomOracle c

/-- The challenge of game G3: a fresh uniform key. -/
@[expose]
noncomputable def fChal [SampleableType M] [SampleableType K] :
    StateT (C →ₒ K).QueryCache ProbComp (C × K) :=
  encChal pke pk g fun _ _ => liftM ($ᵗ K : ProbComp K)

end handlers

/-- The experiment of `jointRun` for the coin table `g` and the keys `(pk, sk)`. -/
@[expose]
noncomputable def jointExp
    [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K]
    (g : M → R) (pk : PK) (sk : SK)
    (adv : IND_CCA_Adversary (uKEM pke prf)) : StateT (JointState M K C) ProbComp Bool :=
  ccaExp pk (jCoin g) jKey (jDec pke pk sk g) (jChal pke pk g) adv

/-- The experiment of `freshKeyRun` for the coin table `g` and the public key `pk`. -/
@[expose]
noncomputable def freshExp
    [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K]
    (g : M → R) (pk : PK) (adv : IND_CCA_Adversary (uKEM pke prf)) :
    StateT (C →ₒ K).QueryCache ProbComp Bool :=
  ccaExp pk (fun x => pure (g x)) (fKey pke pk g) fDec (fChal pke pk g) adv

/-! ### Monad morphisms through the experiment -/

lemma mmap_simulateQ {ι : Type} {spec : OracleSpec ι} {m n : Type → Type}
    [Monad m] [Monad n]
    (φ : m →ᵐ n) (impl : QueryImpl spec m) {α : Type} (oa : OracleComp spec α) :
    φ (simulateQ impl oa) = simulateQ (QueryImpl.mk fun t => φ (impl t)) oa :=
  PFunctor.FreeM.liftM_natural _ φ oa

lemma mmap_decapsOf [DecidableEq C]
    {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
    (φ : m →ᵐ n) (g : M → R) (pk : PK) (sk : SK) (hk : M → m K) (fb : C → m K) (c : C) :
    φ (decapsOf pke g pk sk hk fb c) =
      decapsOf pke g pk sk (fun x => φ (hk x)) (fun c => φ (fb c)) c := by
  unfold decapsOf
  split <;> simp only [MonadHom.mmap_map, MonadHom.mmap_ite]

section hom

variable {m n : Type → Type} [Monad m] [Monad n]
  [MonadLiftT ProbComp m] [MonadLiftT ProbComp n] (φ : m →ᵐ n)
  (hlift : ∀ {α : Type} (x : ProbComp α), φ (liftM x : m α) = liftM x)
include hlift

lemma mmap_ccaHandler
    [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K]
    (coin : M → m R) (hk : M → m K) (dec : C → m (Option K)) :
    (QueryImpl.mk fun t => φ (ccaHandler (pke := pke) (prf := prf) coin hk dec t)) =
      ccaHandler (pke := pke) (prf := prf) (fun x => φ (coin x)) (fun x => φ (hk x))
        (fun c => φ (dec c)) := by
  ext t
  rcases t with (k | x | x) | c
  · exact hlift _
  · rfl
  · rfl
  · rfl

lemma mmap_ccaExp
    [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K]
    (pk : PK) (coin : M → m R) (hk : M → m K) (dec : C → m (Option K))
    (chal : m (C × K)) (adv : IND_CCA_Adversary (uKEM pke prf)) :
    φ (ccaExp pk coin hk dec chal adv) =
      ccaExp pk (fun x => φ (coin x)) (fun x => φ (hk x)) (fun c => φ (dec c)) (φ chal) adv := by
  unfold ccaExp
  simp only [MonadHom.mmap_bind, mmap_simulateQ, mmap_ccaHandler φ hlift, hlift,
    MonadHom.mmap_pure, MonadHom.mmap_ite]

lemma mmap_encChal [SampleableType M] (pk : PK) (g : M → R) (chalKey : M → C → m K) :
    φ (encChal pke pk g chalKey) = encChal pke pk g fun x c => φ (chalKey x c) := by
  unfold encChal
  simp only [MonadHom.mmap_bind, hlift, MonadHom.mmap_pure]

end hom

/-! ### Projections of the state through the experiment -/

/-- `x₁` with its final state projected by `proj` is `x₂` run from the projected state. -/
@[expose]
def ProjComm {σ₁ σ₂ α : Type} (proj : σ₁ → σ₂) (x₁ : StateT σ₁ ProbComp α)
    (x₂ : StateT σ₂ ProbComp α) : Prop :=
  ∀ s, Prod.map id proj <$> x₁.run s = x₂.run (proj s)

namespace ProjComm

variable {σ₁ σ₂ α β : Type} {proj : σ₁ → σ₂}

lemma pure (a : α) : ProjComm proj (pure a) (pure a) := fun s => by simp

lemma bind {x₁ : StateT σ₁ ProbComp α} {x₂ : StateT σ₂ ProbComp α}
    {f₁ : α → StateT σ₁ ProbComp β} {f₂ : α → StateT σ₂ ProbComp β}
    (hx : ProjComm proj x₁ x₂) (hf : ∀ a, ProjComm proj (f₁ a) (f₂ a)) :
    ProjComm proj (x₁ >>= f₁) (x₂ >>= f₂) := fun s => by
  rw [StateT.run_bind, StateT.run_bind, ← hx s, bind_map_left, map_bind]
  exact bind_congr fun p => hf p.1 p.2

lemma liftM (x : ProbComp α) :
    ProjComm proj (liftM x : StateT σ₁ ProbComp α) (liftM x) := fun s => by
  simp

lemma map {x₁ : StateT σ₁ ProbComp α} {x₂ : StateT σ₂ ProbComp α} (f : α → β)
    (hx : ProjComm proj x₁ x₂) : ProjComm proj (f <$> x₁) (f <$> x₂) := by
  rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  exact hx.bind fun a => ProjComm.pure (f a)

lemma seqRight {x₁ : StateT σ₁ ProbComp α} {x₂ : StateT σ₂ ProbComp α}
    {y₁ : StateT σ₁ ProbComp β} {y₂ : StateT σ₂ ProbComp β}
    (hx : ProjComm proj x₁ x₂) (hy : ProjComm proj y₁ y₂) :
    ProjComm proj (x₁ *> y₁) (x₂ *> y₂) := by
  rw [seqRight_eq_bind, seqRight_eq_bind]
  exact hx.bind fun _ => hy

lemma seqRight_unit {x₁ : StateT σ₁ ProbComp Unit}
    {y₁ : StateT σ₁ ProbComp β} {y₂ : StateT σ₂ ProbComp β}
    (hx : ProjComm proj x₁ (Pure.pure ())) (hy : ProjComm proj y₁ y₂) :
    ProjComm proj (x₁ *> y₁) y₂ := by
  have h := hx.seqRight hy
  have he : (Pure.pure () *> y₂ : StateT σ₂ ProbComp β) = y₂ := by simp
  rwa [he] at h

lemma ite (c : Prop) [Decidable c] {x₁ y₁ : StateT σ₁ ProbComp α} {x₂ y₂ : StateT σ₂ ProbComp α}
    (hx : c → ProjComm proj x₁ x₂) (hy : ¬c → ProjComm proj y₁ y₂) :
    ProjComm proj (if c then x₁ else y₁) (if c then x₂ else y₂) := by
  split_ifs with h
  · exact hx h
  · exact hy h

lemma simulateQ {ι : Type} {spec : OracleSpec ι}
    {impl₁ : QueryImpl spec (StateT σ₁ ProbComp)} {impl₂ : QueryImpl spec (StateT σ₂ ProbComp)}
    (h : ∀ t, ProjComm proj (impl₁ t) (impl₂ t)) (oa : OracleComp spec α) :
    ProjComm proj (simulateQ impl₁ oa) (simulateQ impl₂ oa) := fun s =>
  OracleComp.map_run_simulateQ_eq_of_query_map_eq impl₁ impl₂ proj (fun t s => h t s) oa s

end ProjComm

section proj

variable {σ₁ σ₂ : Type} {proj : σ₁ → σ₂}

lemma projComm_ccaHandler
    [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K]
    {coin₁ : M → StateT σ₁ ProbComp R} {coin₂ : M → StateT σ₂ ProbComp R}
    {hk₁ : M → StateT σ₁ ProbComp K} {hk₂ : M → StateT σ₂ ProbComp K}
    {dec₁ : C → StateT σ₁ ProbComp (Option K)} {dec₂ : C → StateT σ₂ ProbComp (Option K)}
    (hcoin : ∀ x, ProjComm proj (coin₁ x) (coin₂ x)) (hkey : ∀ x, ProjComm proj (hk₁ x) (hk₂ x))
    (hdec : ∀ c, ProjComm proj (dec₁ c) (dec₂ c))
    (t : (IND_CCA_oracleSpec (uKEM pke prf)).Domain) :
    ProjComm proj (ccaHandler (pke := pke) (prf := prf) coin₁ hk₁ dec₁ t)
      (ccaHandler (pke := pke) (prf := prf) coin₂ hk₂ dec₂ t) := by
  rcases t with (k | x | x) | c
  · exact ProjComm.liftM _
  · exact hcoin x
  · exact hkey x
  · exact hdec c

lemma projComm_ccaExp
    [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K]
    (pk : PK)
    {coin₁ : M → StateT σ₁ ProbComp R} {coin₂ : M → StateT σ₂ ProbComp R}
    {hk₁ : M → StateT σ₁ ProbComp K} {hk₂ : M → StateT σ₂ ProbComp K}
    {dec₁ : C → StateT σ₁ ProbComp (Option K)} {dec₂ : C → StateT σ₂ ProbComp (Option K)}
    {chal₁ : StateT σ₁ ProbComp (C × K)} {chal₂ : StateT σ₂ ProbComp (C × K)}
    (hcoin : ∀ x, ProjComm proj (coin₁ x) (coin₂ x)) (hkey : ∀ x, ProjComm proj (hk₁ x) (hk₂ x))
    (hdec : ∀ c, ProjComm proj (dec₁ c) (dec₂ c)) (hchal : ProjComm proj chal₁ chal₂)
    (adv : IND_CCA_Adversary (uKEM pke prf)) :
    ProjComm proj (ccaExp pk coin₁ hk₁ dec₁ chal₁ adv) (ccaExp pk coin₂ hk₂ dec₂ chal₂ adv) := by
  unfold ccaExp
  refine (ProjComm.simulateQ (projComm_ccaHandler hcoin hkey hdec) _).bind fun st => ?_
  refine (ProjComm.liftM _).bind fun b => hchal.bind fun ck => ?_
  refine (ProjComm.liftM _).bind fun kr => ?_
  refine (ProjComm.simulateQ (projComm_ccaHandler hcoin hkey fun c =>
    ProjComm.ite _ (fun _ => ProjComm.pure _) fun _ => hdec c) _).bind fun b' => ProjComm.pure _

lemma projComm_decapsOf [DecidableEq C] (g : M → R) (pk : PK) (sk : SK)
    {hk₁ : M → StateT σ₁ ProbComp K} {hk₂ : M → StateT σ₂ ProbComp K}
    {fb₁ : C → StateT σ₁ ProbComp K} {fb₂ : C → StateT σ₂ ProbComp K}
    (hkey : ∀ x, ProjComm proj (hk₁ x) (hk₂ x)) (hfb : ∀ c, ProjComm proj (fb₁ c) (fb₂ c))
    (c : C) :
    ProjComm proj (decapsOf pke g pk sk hk₁ fb₁ c) (decapsOf pke g pk sk hk₂ fb₂ c) := by
  unfold decapsOf
  split
  · exact (hfb c).map _
  · exact ProjComm.ite _ (fun _ => (hkey _).map _) fun _ => (hfb c).map _

lemma projComm_encChal [SampleableType M] (pk : PK) (g : M → R)
    {k₁ : M → C → StateT σ₁ ProbComp K} {k₂ : M → C → StateT σ₂ ProbComp K}
    (hk : ∀ x c, ProjComm proj (k₁ x c) (k₂ x c)) :
    ProjComm proj (encChal pke pk g k₁) (encChal pke pk g k₂) := by
  unfold encChal
  exact (ProjComm.liftM _).bind fun x => (hk _ _).bind fun k => ProjComm.pure _

end proj

/-! ### The key table as an oracle -/

/-- The oracle world of the key table `h`: uniform sampling and the key oracle. -/
abbrev KeySpec (M K : Type) := unifSpec + (M →ₒ K)

/-- Lift of a stateful `ProbComp` computation into the key-table world. -/
@[expose]
noncomputable def liftKS {σ : Type} : StateT σ ProbComp →ᵐ StateT σ (OracleComp (KeySpec M K)) :=
  StateT.mapHom (MonadHom.ofLift ProbComp (OracleComp (KeySpec M K)))

/-- A query to the key oracle. -/
@[expose]
noncomputable def keyQ {σ : Type} (msg : M) : StateT σ (OracleComp (KeySpec M K)) K :=
  StateT.lift (liftM ((KeySpec M K).query (.inr msg)))

/-- The key oracle answered by the eager table `h`. -/
@[expose]
noncomputable def eagerHom {σ : Type} (h : M → K) :
    StateT σ (OracleComp (KeySpec M K)) →ᵐ StateT σ ProbComp :=
  StateT.mapHom (simulateQ' (unifFwdAnswerImpl (QueryImpl.ofFn (spec := M →ₒ K) h)))

/-- The key oracle answered by the lazy cache, appended to the state. -/
@[expose]
noncomputable def lazyHom [DecidableEq M] [SampleableType K] {σ : Type} :
    StateT σ (OracleComp (KeySpec M K)) →ᵐ StateT (σ × (M →ₒ K).QueryCache) ProbComp where
  toFun _ x := StateT.mk fun p =>
    (fun z => (z.1.1, (z.1.2, z.2))) <$> (simulateQ (M →ₒ K).romImpl (x.run p.1)).run p.2
  toFun_pure' a := by
    ext p
    simp
  toFun_bind' x y := by
    ext p
    simp [StateT.run_bind, map_bind, bind_map_left]

section keyHoms

variable {σ : Type}

lemma eagerHom_liftKS (h : M → K) {α : Type} (x : StateT σ ProbComp α) :
    eagerHom h (liftKS x) = x := by
  ext s
  simp [eagerHom, liftKS, simulateQ_unifFwdAnswerImpl_liftM]

lemma eagerHom_keyQ (h : M → K) (msg : M) :
    eagerHom (σ := σ) h (keyQ msg) = pure (h msg) := by
  ext s
  simp [eagerHom, keyQ, unifFwdAnswerImpl]
  rfl

lemma liftM_keySpec_eq {α : Type} (x : ProbComp α) :
    (liftM x : StateT σ (OracleComp (KeySpec M K)) α) = StateT.mk fun s =>
      (liftM ((StateT.lift x : StateT σ ProbComp α).run s) : OracleComp (KeySpec M K) _) := rfl

lemma eagerHom_liftM (h : M → K) {α : Type} (x : ProbComp α) :
    eagerHom (σ := σ) h (liftM x) = liftM x := by
  rw [liftM_keySpec_eq]
  ext s
  simp [eagerHom, simulateQ_unifFwdAnswerImpl_liftM]

lemma lazyHom_liftKS_run [DecidableEq M] [SampleableType K]
    {α : Type} (x : StateT σ ProbComp α) (p : σ × (M →ₒ K).QueryCache) :
    (lazyHom (M := M) (K := K) (liftKS x)).run p = (fun z => (z.1, (z.2, p.2))) <$> x.run p.1 := by
  simp [lazyHom, liftKS, OracleSpec.simulateQ_romImpl_liftM_run]

lemma lazyHom_keyQ_run [DecidableEq M] [SampleableType K] (msg : M) (p : σ × (M →ₒ K).QueryCache) :
    (lazyHom (keyQ msg)).run p =
      (fun z => (z.1, (p.1, z.2))) <$> ((M →ₒ K).randomOracle msg).run p.2 := by
  simp [lazyHom, keyQ]

lemma lazyHom_liftM [DecidableEq M] [SampleableType K] {α : Type} (x : ProbComp α) :
    lazyHom (M := M) (K := K) (σ := σ) (liftM x) = liftM x := by
  rw [liftM_keySpec_eq]
  ext p
  simp [lazyHom, OracleSpec.simulateQ_romImpl_liftM_run]

end keyHoms

/-! ### Game G1 with the key table as an oracle -/

/-- Game G1 with the touch log of `loggedFallbackRun`, run in the key-table world: key reads are
queries to the key oracle. -/
@[expose]
noncomputable def keyExp
    [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K]
    (g : M → R) (pk : PK) (sk : SK) (adv : IND_CCA_Adversary (uKEM pke prf)) :
    StateT (TouchState M C K) (OracleComp (KeySpec M K)) Bool :=
  ccaExp pk (fun msg => liftKS (touchMsg msg) *> pure (g msg))
    (fun msg => liftKS (touchMsg msg) *> keyQ msg)
    (fun c => liftKS (touchDec pke sk c) *>
      decapsOf pke g pk sk (fun msg => keyQ msg)
        (fun c' => liftKS (liftCache ((C →ₒ K).randomOracle c'))) c)
    (encChal pke pk g fun msg _ => liftKS (touchMsg msg) *> keyQ msg) adv

/-- The experiment of `loggedFallbackRun` for the key table `h`. -/
@[expose]
noncomputable def loggedExp
    [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K]
    (g : M → R) (h : M → K) (pk : PK) (sk : SK)
    (adv : IND_CCA_Adversary (uKEM pke prf)) : StateT (TouchState M C K) ProbComp Bool :=
  ccaExp pk (fun msg => touchMsg msg *> pure (g msg))
    (fun msg => touchMsg msg *> pure (h msg))
    (fun c => touchDec pke sk c *>
      decapsOf pke g pk sk (fun msg => pure (h msg))
        (fun c' => liftCache ((C →ₒ K).randomOracle c')) c)
    (encChal pke pk g fun msg _ => touchMsg msg *> pure (h msg)) adv

lemma eagerHom_keyExp
    [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K]
    (g : M → R) (h : M → K) (pk : PK) (sk : SK)
    (adv : IND_CCA_Adversary (uKEM pke prf)) :
    eagerHom h (keyExp g pk sk adv) = loggedExp g h pk sk adv := by
  simp only [keyExp, loggedExp, mmap_ccaExp _ (eagerHom_liftM h), MonadHom.mmap_seqRight,
    eagerHom_liftKS, eagerHom_keyQ, MonadHom.mmap_pure, mmap_decapsOf,
    mmap_encChal _ (eagerHom_liftM h)]

lemma jointLog_run (f : JointLog M → JointLog M) (s : JointState M K C) :
    (jointLog f).run s = pure ((), (s.1, f s.2)) := rfl

lemma jointKeyRead_run [DecidableEq M] [SampleableType K] (msg : M) (s : JointState M K C) :
    (jointKeyRead msg).run s = (fun p => (p.1, ((p.2, s.1.2), s.2))) <$>
      ((M →ₒ K).randomOracle msg).run s.1.1 := by
  simp only [StateT.run, jointKeyRead, map_eq_bind_pure_comp]
  rfl

lemma jointFallback_run [DecidableEq C] [SampleableType K] (c : C) (s : JointState M K C) :
    (jointFallback c).run s = (fun p => (p.1, ((s.1.1, p.2), s.2))) <$>
      ((C →ₒ K).randomOracle c).run s.1.2 := by
  simp only [StateT.run, jointFallback, map_eq_bind_pure_comp]
  rfl

lemma liftCache_run {α : Type} (x : StateT (C →ₒ K).QueryCache ProbComp α) (s : TouchState M C K) :
    (liftCache x).run s = (fun p => (p.1, (p.2, s.2))) <$> x.run s.1 := by
  simp only [StateT.run, liftCache, map_eq_bind_pure_comp]
  rfl

/-- The projection of the joint state onto the state of `keyExp` under `lazyHom`. -/
@[expose]
def projJ (s : JointState M K C) : TouchState M C K × (M →ₒ K).QueryCache :=
  ((s.1.2, s.2.touched), s.1.1)

lemma projJ_jointLog_touch [DecidableEq M] [SampleableType K]
    (msg : M) (f : JointLog M → JointLog M)
    (hf : ∀ l, (f l).touched = msg :: l.touched) :
    ProjComm projJ (jointLog (K := K) (C := C) f) (lazyHom (liftKS (touchMsg msg))) := by
  intro s
  simp [jointLog_run, lazyHom_liftKS_run, touchMsg_run, projJ, hf]

lemma projJ_jointLog_same (f : JointLog M → JointLog M) (hf : ∀ l, (f l).touched = l.touched) :
    ProjComm projJ (jointLog (K := K) (C := C) f) (pure ()) := by
  intro s
  simp [jointLog_run, projJ, hf]

lemma projJ_keyRead [DecidableEq M] [SampleableType K] (msg : M) :
    ProjComm projJ (jointKeyRead (K := K) (C := C) msg) (lazyHom (keyQ msg)) := by
  intro s
  simp [jointKeyRead_run, lazyHom_keyQ_run, projJ]

lemma projJ_fallback [DecidableEq M] [DecidableEq C] [SampleableType K] (c : C) :
    ProjComm projJ (jointFallback (M := M) (K := K) c)
      (lazyHom (liftKS (liftCache ((C →ₒ K).randomOracle c)))) := by
  intro s
  simp [jointFallback_run, lazyHom_liftKS_run, liftCache_run, projJ]

lemma projJ_touchDec [DecidableEq M] [SampleableType K] (sk : SK) (c : C) :
    ProjComm projJ (jointTouchDec (K := K) pke sk c) (lazyHom (liftKS (touchDec pke sk c))) := by
  rcases hd : pke.decrypt sk c with _ | msg
  · simp only [jointTouchDec, touchDec, hd]
    intro s
    simp [projJ]
  · simp only [jointTouchDec, touchDec, hd]
    exact projJ_jointLog_touch msg _ fun _ => rfl

lemma projJ_jointExp
    [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K]
    (g : M → R) (pk : PK) (sk : SK) (adv : IND_CCA_Adversary (uKEM pke prf)) :
    ProjComm projJ (jointExp g pk sk adv) (lazyHom (keyExp g pk sk adv)) := by
  simp only [keyExp, mmap_ccaExp _ lazyHom_liftM, MonadHom.mmap_seqRight, MonadHom.mmap_pure,
    mmap_decapsOf, mmap_encChal _ lazyHom_liftM]
  refine projComm_ccaExp pk (fun msg => ?_) (fun msg => ?_) (fun c => ?_) ?_ adv
  · exact (projJ_jointLog_touch msg _ fun _ => rfl).seqRight (ProjComm.pure _)
  · exact (projJ_jointLog_touch msg _ fun _ => rfl).seqRight (projJ_keyRead msg)
  · refine (projJ_touchDec sk c).seqRight (projComm_decapsOf g pk sk (fun x => ?_)
      (fun c' => projJ_fallback c') c)
    exact ProjComm.seqRight_unit (projJ_jointLog_same _ fun _ => rfl) (projJ_keyRead x)
  · exact projComm_encChal pk g fun msg _ =>
      (projJ_jointLog_touch msg _ fun _ => rfl).seqRight (projJ_keyRead msg)

/-! ### Eager-to-lazy key table -/

lemma simulateQ_eager_keyExp_run
    [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K]
    (g : M → R) (h : M → K) (pk : PK) (sk : SK)
    (adv : IND_CCA_Adversary (uKEM pke prf)) (s : TouchState M C K) :
    simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn (spec := M →ₒ K) h))
      ((keyExp g pk sk adv).run s) = (loggedExp g h pk sk adv).run s := by
  rw [← eagerHom_keyExp]
  rfl

lemma romImpl_keyExp_run'
    [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K]
    (g : M → R) (pk : PK) (sk : SK)
    (adv : IND_CCA_Adversary (uKEM pke prf)) (s : TouchState M C K)
    (f : Bool × TouchState M C K → Bool × Bool) :
    (simulateQ (M →ₒ K).romImpl ((keyExp g pk sk adv).run s) >>= fun z => pure (f z)).run' ∅ =
      (fun w => f (w.1, w.2.1)) <$> (lazyHom (keyExp g pk sk adv)).run (s, ∅) := by
  change _ = _ <$> ((fun z => (z.1.1, (z.1.2, z.2))) <$>
    (simulateQ (M →ₒ K).romImpl ((keyExp g pk sk adv).run s)).run ∅)
  simp [StateT.run'_eq, Functor.map_map]

lemma evalDistEq_logged_joint
    [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K]
    [Fintype M] (g : M → R) (pk : PK) (sk : SK)
    (adv : IND_CCA_Adversary (uKEM pke prf)) :
    (($ᵗ (M → K) : ProbComp (M → K)) >>= fun h =>
        (loggedExp g h pk sk adv).run (∅, []) >>= fun z =>
          (pure (z.1, touchedBad pke pk sk g z.2.2) : ProbComp (Bool × Bool))) =ᵈ
      ((jointExp g pk sk adv).run ((∅, ∅), JointLog.empty) >>= fun z =>
          (pure (z.1, (jointFlags pke pk sk g z.2.2).touched) : ProbComp (Bool × Bool))) := by
  let : MeasurableSpace (Bool × Bool) := ⊤
  have hT := evalDist_simulateQ_romImpl_run'_eq_completeTable (spec := M →ₒ K)
    ((keyExp g pk sk adv).run (∅, []) >>= fun z =>
      (pure (z.1, touchedBad pke pk sk g z.2.2) : OracleComp (KeySpec M K) (Bool × Bool))) ∅
  simp only [completeTable_empty, simulateQ_bind, simulateQ_pure,
    simulateQ_eager_keyExp_run] at hT
  rw [romImpl_keyExp_run'] at hT
  refine (EvalDistEq.of_evalDist_eq hT).symm.trans ?_
  have hP := projJ_jointExp g pk sk adv ((∅, ∅), JointLog.empty)
  change _ = (lazyHom (keyExp g pk sk adv)).run ((∅, []), ∅) at hP
  rw [← hP, Functor.map_map, map_eq_bind_pure_comp]
  exact EvalDistEq.rfl

lemma loggedFallbackRun_eq
    [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K]
    [Fintype M] (adv : IND_CCA_Adversary (uKEM pke prf)) :
    loggedFallbackRun adv = ($ᵗ (M → R) : ProbComp (M → R)) >>= fun g =>
      ($ᵗ (M → K) : ProbComp (M → K)) >>= fun h => pke.keygen >>= fun kp =>
        (loggedExp g h kp.1 kp.2 adv).run (∅, []) >>= fun z =>
          (pure (z.1, touchedBad pke kp.1 kp.2 g z.2.2) : ProbComp (Bool × Bool)) := rfl

lemma map_jointRun_eq
    [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K]
    [Fintype M] {β : Type} (f : Bool × JointFlags → β)
    (adv : IND_CCA_Adversary (uKEM pke prf)) :
    f <$> jointRun adv = ($ᵗ (M → R) : ProbComp (M → R)) >>= fun g =>
      pke.keygen >>= fun kp =>
        (jointExp g kp.1 kp.2 adv).run ((∅, ∅), JointLog.empty) >>= fun z =>
          (pure (f (z.1, jointFlags pke kp.1 kp.2 g z.2.2)) : ProbComp β) := by
  simp only [jointRun, map_bind, map_pure]
  rfl

theorem evalDistEq_loggedFallbackRun_jointRun
    [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K]
    [Fintype M]
    (adv : IND_CCA_Adversary (uKEM pke prf)) :
    loggedFallbackRun adv =ᵈ (fun z => (z.1, z.2.touched)) <$> jointRun adv := by
  rw [loggedFallbackRun_eq, map_jointRun_eq]
  refine EvalDistEq.bind_right _ fun g => ?_
  let : MeasurableSpace (Bool × Bool) := ⊤
  refine (EvalDistEq.of_evalDist_eq (OracleComp.evalDist_bind_bind_swap _ _ _)).trans ?_
  exact EvalDistEq.bind_right _ fun kp => evalDistEq_logged_joint g kp.1 kp.2 adv

lemma touchMsg_projComm_fst (msg : M) :
    ProjComm Prod.fst (touchMsg (C := C) (K := K) msg) (pure ()) := fun s => by
  simp [touchMsg_run]

lemma touchDec_projComm_fst (sk : SK) (c : C) :
    ProjComm Prod.fst (touchDec (K := K) pke sk c) (pure ()) := by
  unfold touchDec
  split
  · exact touchMsg_projComm_fst _
  · exact ProjComm.pure ()

/-- `fallbackRun` is the bit of `loggedFallbackRun`. -/
lemma fallbackRun_eq_map_loggedFallbackRun
    [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K]
    [Fintype M] (adv : IND_CCA_Adversary (uKEM pke prf)) :
    fallbackRun adv = Prod.fst <$> loggedFallbackRun adv := by
  rw [loggedFallbackRun_eq]
  simp only [fallbackRun, map_bind, map_pure]
  refine bind_congr fun g => bind_congr fun h => bind_congr fun kp => ?_
  have hP : ProjComm Prod.fst (loggedExp g h kp.1 kp.2 adv)
      (ccaExp (m := StateT (C →ₒ K).QueryCache ProbComp) kp.1 (fun msg => pure (g msg))
        (fun msg => pure (h msg))
        (decapsOf pke g kp.1 kp.2 (fun msg => pure (h msg)) fun c => (C →ₒ K).randomOracle c)
        (encChal pke kp.1 g fun msg _ => pure (h msg)) adv) := by
    refine projComm_ccaExp kp.1 (fun msg => ?_) (fun msg => ?_) (fun c => ?_) ?_ adv
    · exact (touchMsg_projComm_fst msg).seqRight_unit (ProjComm.pure _)
    · exact (touchMsg_projComm_fst msg).seqRight_unit (ProjComm.pure _)
    · refine (touchDec_projComm_fst kp.2 c).seqRight_unit
        (projComm_decapsOf g kp.1 kp.2 (fun _ => ProjComm.pure _) (fun c' s => ?_) c)
      simp [liftCache_run]
    · exact projComm_encChal kp.1 g fun msg _ =>
        (touchMsg_projComm_fst msg).seqRight_unit (ProjComm.pure _)
  obtain ⟨pk, sk⟩ := kp
  rw [StateT.run'_eq, ← hP (∅, []), Functor.map_map]
  simp only [map_eq_bind_pure_comp]
  rfl

/-- Eager-to-lazy key table. The bit of game G1 has the law of the bit of `jointRun`. -/
theorem evalDist_fallbackRun_eq_jointRun
    [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K]
    [Fintype M] (adv : IND_CCA_Adversary (uKEM pke prf)) :
    𝒟[fallbackRun adv] = 𝒟[Prod.fst <$> jointRun adv] := by
  rw [fallbackRun_eq_map_loggedFallbackRun]
  have h := (evalDistEq_loggedFallbackRun_jointRun adv).map Prod.fst
  rw [Functor.map_map] at h
  exact h.evalDist_eq

theorem prEvent_jointRun_touched_eq
    [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K]
    [Fintype M] (adv : IND_CCA_Adversary (uKEM pke prf)) :
    Pr{let z ← jointRun adv}[z.2.touched = true] =
      Pr{let z ← loggedFallbackRun adv}[z.2 = true] := by
  have h := (evalDistEq_loggedFallbackRun_jointRun adv).prEvent_eq fun z => z.2 = true
  rw [prEvent_map] at h
  exact h.symm

end FujisakiOkamoto.UTransformSecurity

end
