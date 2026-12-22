/-
Copyright (c) 2026 Skas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skas
-/

module

public import VCVio.CryptoFoundations.FujisakiOkamoto.UTransform.SimDefs
public import VCVio.OracleComp.QueryTracking.QueryBound.Weighted
public import VCVio.OracleComp.QueryTracking.RandomOracle.ExpectedFreshQueryInfinite
public import VCVio.CryptoFoundations.GroupModel.LinearFunctional.LazyTable
public import VCVio.OracleComp.QueryTracking.CostModel.Simulation

/-!
# Touch bound for the simulation hop

Each touched message has fresh coins when it is first touched, so it is bad with probability at most
the decryption-error parameter `δ` after averaging over key generation. The adversary touches at
most `qH₁ + qH₂ + qD₁ + qD₂ + 1` messages.
-/

public section

open OracleComp OracleSpec ENNReal MeasureTheory
open KEMScheme PRFScheme

namespace FujisakiOkamoto.UTransformSecurity

variable {M PK SK R C KPRF K : Type}
  [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K]
  {pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C} {prf : PRFScheme KPRF C K}

/-- Flag state of the touch simulation: the lazy `C → K` cache together with whether some touched
message has been bad under the coin table. -/
abbrev FlagState (C K : Type) := (C →ₒ K).QueryCache × Bool

/-- Oracle interface of the touch simulation: uniform samples and the coin and key tables. -/
abbrev TouchSpec (M R K : Type) := unifSpec + ((M →ₒ R) + (M →ₒ K))

/-- Lifts a computation on the lazy `C → K` cache to the flag state. -/
@[expose]
def liftFlagCache {α : Type}
    (x : StateT (C →ₒ K).QueryCache (OracleComp (TouchSpec M R K)) α) :
    StateT (FlagState C K) (OracleComp (TouchSpec M R K)) α :=
  fun s => do
    let (a, q) ← x s.1
    pure (a, (q, s.2))

/-- Reads the coin `u` of `msg` and sets the flag when `msg` is bad under `u`. -/
@[expose]
def touchCoin (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C) (pk : PK) (sk : SK)
    (msg : M) : StateT (FlagState C K) (OracleComp (TouchSpec M R K)) R := fun s => do
  let u ← HasQuery.query (spec := TouchSpec M R K) (m := OracleComp (TouchSpec M R K))
    (Sum.inr (Sum.inl msg))
  pure (u, (s.1, s.2 || decide (pke.decrypt sk (pke.encrypt pk msg u) ≠ some msg)))

/-- Key-table answer for `msg`, without touching the coin. -/
@[expose]
def keyQuery (msg : M) : StateT (FlagState C K) (OracleComp (TouchSpec M R K)) K :=
  fun s => do
    let k ← HasQuery.query (spec := TouchSpec M R K) (m := OracleComp (TouchSpec M R K))
      (Sum.inr (Sum.inr msg))
    pure (k, s)

/-- Key answer for a touched message: touch the coin, then read the key table. -/
@[expose]
def touchKey (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C) (pk : PK) (sk : SK)
    (msg : M) : StateT (FlagState C K) (OracleComp (TouchSpec M R K)) K := do
  let _ ← touchCoin pke pk sk msg
  keyQuery msg

/-- Fallback key of an implicitly rejected ciphertext, read from the lazy `C → K` cache. -/
@[expose]
def touchFallback (c : C) : StateT (FlagState C K) (OracleComp (TouchSpec M R K)) K :=
  liftFlagCache fun cache => liftM (((C →ₒ K).randomOracle c).run cache)

/-- The challenge of the touch simulation: a uniform message, encrypted under the coin read
from the coin table, and keyed from the key table. -/
@[expose]
def touchChal (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C) (pk : PK) (sk : SK) :
    StateT (FlagState C K) (OracleComp (TouchSpec M R K)) (C × K) := do
  let msg ← liftM ($ᵗ M : ProbComp M)
  let u ← touchCoin pke pk sk msg
  let k ← keyQuery msg
  pure (pke.encrypt pk msg u, k)

/-- Decapsulation of the touch simulation: a decrypted message is touched, and its key comes from
the key table when the ciphertext re-encrypts under the coins read from the table. -/
@[expose]
def touchDecap (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C) (pk : PK) (sk : SK)
    (fb : C → StateT (FlagState C K) (OracleComp (TouchSpec M R K)) K) (c : C) :
    StateT (FlagState C K) (OracleComp (TouchSpec M R K)) (Option K) :=
  match pke.decrypt sk c with
  | none => some <$> fb c
  | some msg => do
    let u ← touchCoin pke pk sk msg
    if pke.encrypt pk msg u = c then some <$> keyQuery msg else some <$> fb c

/-- The IND-CCA experiment on the touch simulation, with the flag in the state. -/
@[expose]
noncomputable def flagExp (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C) (pk : PK) (sk : SK)
    (adv : IND_CCA_Adversary (uKEM pke prf)) :
    StateT (FlagState C K) (OracleComp (TouchSpec M R K)) Bool :=
  ccaExp pk (touchCoin pke pk sk) (touchKey pke pk sk)
    (touchDecap pke pk sk touchFallback) (touchChal pke pk sk) adv

/-! ### Step 1: the eager tables against the flagged touch simulation

`TabRel` relates an eager computation over `TouchState` (a `ProbComp` run) to a flagged computation
over `FlagState` (an `OracleComp` over `TouchSpec`). After simulation by the tables `g` and `h`,
the two agree from every related state. Stepping through the experiment gives the equality
`loggedFallbackRun_eq_tabled`, which moves the tables outside the whole run. -/

/-- The flag view of a touch state: the same lazy `C → K` cache, with the flag set exactly when some
touched message is bad under the coins `g`. -/
@[expose]
def flagOf (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C) (pk : PK) (sk : SK) (g : M → R)
    (s : TouchState M C K) : FlagState C K :=
  (s.1, touchedBad pke pk sk g s.2)

/-- Eager and flagged computations agree after simulation by the tables `g` and `h`: from every
eager state `s`, the flagged computation started at `π s` simulates to the eager result with its
final state mapped by `π`. -/
@[expose]
def TabRel (g : M → R) (h : M → K) {S₁ S₂ α : Type} (π : S₁ → S₂)
    (x : StateT S₁ ProbComp α) (y : StateT S₂ (OracleComp (TouchSpec M R K)) α) : Prop :=
  ∀ s : S₁, simulateQ (tableImpl g h) (y.run (π s)) = (fun p => (p.1, π p.2)) <$> x.run s

omit [DecidableEq M] [SampleableType M] [SampleableType R] [SampleableType K] in
lemma simulateQ_tableImpl_liftM_touch (g : M → R) (h : M → K) {α : Type} (p : ProbComp α) :
    simulateQ (tableImpl g h) (liftM p : OracleComp (TouchSpec M R K) α) = p :=
  simulateQ_unifFwdAnswerImpl_liftM _ p

omit [DecidableEq M] [SampleableType M] [SampleableType R] [SampleableType K] in
lemma simulateQ_tableImpl_coin_touch (g : M → R) (h : M → K) (msg : M) :
    simulateQ (tableImpl g h)
      (HasQuery.query (spec := TouchSpec M R K) (m := OracleComp (TouchSpec M R K))
        (Sum.inr (Sum.inl msg))) = pure (g msg) := by
  simp only [HasQuery.instOfMonadLift_query, simulateQ_spec_query]
  rfl

omit [DecidableEq M] [SampleableType M] [SampleableType R] [SampleableType K] in
lemma simulateQ_tableImpl_key_touch (g : M → R) (h : M → K) (msg : M) :
    simulateQ (tableImpl g h)
      (HasQuery.query (spec := TouchSpec M R K) (m := OracleComp (TouchSpec M R K))
        (Sum.inr (Sum.inr msg))) = pure (h msg) := by
  simp only [HasQuery.instOfMonadLift_query, simulateQ_spec_query]
  rfl

omit [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType K] in
/-- Running `touchMsg` records the message in the touch state. -/
lemma touchMsg_run (msg : M) (s : TouchState M C K) :
    (touchMsg (C := C) (K := K) msg).run s = pure ((), (s.1, msg :: s.2)) := rfl

omit [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K] in
/-- Running `touchCoin` reads the coin of `msg` and sets the flag when `msg` is bad under it. -/
lemma touchCoin_run (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C) (pk : PK) (sk : SK)
    (msg : M) (s : FlagState C K) :
    (touchCoin pke pk sk msg).run s =
      (HasQuery.query (spec := TouchSpec M R K) (m := OracleComp (TouchSpec M R K))
        (Sum.inr (Sum.inl msg))) >>= fun u =>
        pure (u, (s.1, s.2 || decide (pke.decrypt sk (pke.encrypt pk msg u) ≠ some msg))) := rfl

omit [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K] in
/-- Running `keyQuery` reads the key table at `msg` and leaves the state unchanged. -/
lemma keyQuery_run (msg : M) (s : FlagState C K) :
    (keyQuery msg).run s =
      (HasQuery.query (spec := TouchSpec M R K) (m := OracleComp (TouchSpec M R K))
        (Sum.inr (Sum.inr msg))) >>= fun k => pure (k, s) := rfl

omit [DecidableEq M] [SampleableType M] [SampleableType R] [SampleableType K] in
lemma tabRel_pure (g : M → R) (h : M → K) {S₁ S₂ α : Type} (π : S₁ → S₂) (a : α) :
    TabRel g h π (pure a : StateT S₁ ProbComp α)
      (pure a : StateT S₂ (OracleComp (TouchSpec M R K)) α) := by
  unfold TabRel
  intro s
  simp only [StateT.run_pure, simulateQ_pure, map_pure]

omit [DecidableEq M] [SampleableType M] [SampleableType R] [SampleableType K] in
lemma tabRel_bind {g : M → R} {h : M → K} {S₁ S₂ α β : Type} {π : S₁ → S₂}
    {x : StateT S₁ ProbComp α} {y : StateT S₂ (OracleComp (TouchSpec M R K)) α}
    {f : α → StateT S₁ ProbComp β} {f' : α → StateT S₂ (OracleComp (TouchSpec M R K)) β}
    (hx : TabRel g h π x y) (hf : ∀ a, TabRel g h π (f a) (f' a)) :
    TabRel g h π (x >>= f) (y >>= f') := by
  unfold TabRel at *
  intro s
  simp only [StateT.run_bind, simulateQ_bind, hx s, map_bind, bind_map_left]
  congr 1
  funext p
  exact hf p.1 p.2

omit [DecidableEq M] [SampleableType M] [SampleableType R] [SampleableType K] in
lemma tabRel_map {g : M → R} {h : M → K} {S₁ S₂ α β : Type} {π : S₁ → S₂} (F : α → β)
    {x : StateT S₁ ProbComp α} {y : StateT S₂ (OracleComp (TouchSpec M R K)) α}
    (hx : TabRel g h π x y) : TabRel g h π (F <$> x) (F <$> y) := by
  simp only [map_eq_bind_pure_comp]
  exact tabRel_bind hx fun a => tabRel_pure g h π (F a)

omit [DecidableEq M] [SampleableType M] [SampleableType R] [SampleableType K] in
lemma tabRel_liftM (g : M → R) (h : M → K) {S₁ S₂ α : Type} (π : S₁ → S₂) (p : ProbComp α) :
    TabRel g h π (liftM p : StateT S₁ ProbComp α)
      (liftM p : StateT S₂ (OracleComp (TouchSpec M R K)) α) := by
  unfold TabRel
  intro s
  change simulateQ (tableImpl g h)
      ((liftM (liftM p : StateT S₂ (OracleComp unifSpec) α) :
        StateT S₂ (OracleComp (TouchSpec M R K)) α).run (π s)) = _
  rw [liftM_StateT_eq, StateT.run_mk]
  simp [simulateQ_tableImpl_liftM_touch]

omit [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K] in
lemma tabRel_liftCache (g : M → R) (h : M → K)
    (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C)
    (pk : PK) (sk : SK) (x : StateT (C →ₒ K).QueryCache ProbComp K) :
    TabRel g h (flagOf pke pk sk g) (liftCache x)
      (liftFlagCache fun cache => (liftM (x.run cache) : OracleComp (TouchSpec M R K) _)) := by
  unfold TabRel
  rintro ⟨q, log⟩
  change simulateQ (tableImpl g h)
      ((liftM (x.run q) : OracleComp (TouchSpec M R K) (K × (C →ₒ K).QueryCache)) >>=
        fun r => pure (r.1, (r.2, touchedBad pke pk sk g log))) =
    (fun p => (p.1, flagOf pke pk sk g p.2)) <$> ((x.run q) >>= fun r => pure (r.1, (r.2, log)))
  rw [simulateQ_bind, simulateQ_tableImpl_liftM_touch]
  simp only [simulateQ_pure, map_bind, map_pure, flagOf]

omit [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K] in
lemma tabRel_keyQuery (g : M → R) (h : M → K) {S₁ : Type} (π : S₁ → FlagState C K) (msg : M) :
    TabRel g h π (pure (h msg) : StateT S₁ ProbComp K) (keyQuery (C := C) msg) := by
  unfold TabRel
  intro s
  simp only [keyQuery_run, StateT.run_pure, simulateQ_bind, simulateQ_tableImpl_key_touch,
    simulateQ_pure, pure_bind, map_pure]

omit [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K] in
lemma tabRel_coin (g : M → R) (h : M → K) (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C)
    (pk : PK) (sk : SK) (msg : M) :
    TabRel g h (flagOf pke pk sk g) (touchMsg (C := C) (K := K) msg *> pure (g msg))
      (touchCoin pke pk sk msg) := by
  unfold TabRel
  rintro ⟨q, log⟩
  simp only [flagOf, touchCoin_run, touchMsg_run, seqRight_eq_bind, StateT.run_bind,
    StateT.run_pure, pure_bind, simulateQ_bind, simulateQ_tableImpl_coin_touch, simulateQ_pure,
    map_pure, touchedBad, List.any_cons, Bool.or_comm]

omit [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K] in
lemma tabRel_key (g : M → R) (h : M → K) (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C)
    (pk : PK) (sk : SK) (msg : M) :
    TabRel g h (flagOf pke pk sk g) (touchMsg (C := C) (K := K) msg *> pure (h msg))
      (touchKey pke pk sk msg) := by
  have e : (touchMsg (C := C) (K := K) msg *> pure (h msg) : StateT (TouchState M C K) ProbComp K)
      = (touchMsg msg *> pure (g msg)) >>= fun _ => pure (h msg) := by
    simp only [seqRight_eq_bind, bind_assoc, pure_bind]
  rw [e]
  unfold touchKey
  exact tabRel_bind (tabRel_coin g h pke pk sk msg) fun _ =>
    tabRel_keyQuery g h (flagOf pke pk sk g) msg

omit [SampleableType M] [SampleableType R] in
lemma tabRel_dec (g : M → R) (h : M → K) (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C)
    (pk : PK) (sk : SK) (c : C) :
    TabRel g h (flagOf pke pk sk g)
      (touchDec pke sk c *> decapsOf pke g pk sk (fun msg => pure (h msg))
        (fun c' => liftCache ((C →ₒ K).randomOracle c')) c)
      (touchDecap pke pk sk touchFallback c) := by
  rcases hd : pke.decrypt sk c with _ | msg
  · simp only [touchDec, touchDecap, decapsOf, hd]
    exact tabRel_map some (tabRel_liftCache g h pke pk sk _)
  · have e1 : (touchDec pke sk c *> decapsOf pke g pk sk (fun msg => pure (h msg))
        (fun c' => liftCache ((C →ₒ K).randomOracle c')) c : StateT (TouchState M C K) ProbComp
          (Option K)) = (touchMsg msg *> pure (g msg)) >>= fun u =>
            (if pke.encrypt pk msg u = c then some <$> pure (h msg)
              else some <$> liftCache ((C →ₒ K).randomOracle c)) := by
      simp only [touchDec, decapsOf, hd, seqRight_eq_bind, bind_assoc, pure_bind]
    have e2 : touchDecap pke pk sk (touchFallback (M := M) (R := R) (K := K)) c =
        touchCoin pke pk sk msg >>= fun u =>
        (if pke.encrypt pk msg u = c then some <$> keyQuery msg
          else some <$> touchFallback c) := by
      simp only [touchDecap, hd]
    rw [e1, e2]
    refine tabRel_bind (tabRel_coin g h pke pk sk msg) fun u => ?_
    split_ifs
    · exact tabRel_map some (tabRel_keyQuery g h (flagOf pke pk sk g) msg)
    · exact tabRel_map some (tabRel_liftCache g h pke pk sk _)

omit [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K] in
lemma tabRel_chal_msg (g : M → R) (h : M → K)
    (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C) (pk : PK) (sk : SK) (msg : M) :
    TabRel g h (flagOf pke pk sk g)
      ((touchMsg (C := C) (K := K) msg *> pure (h msg)) >>= fun k =>
        pure (pke.encrypt pk msg (g msg), k))
      (touchCoin pke pk sk msg >>= fun u => keyQuery msg >>= fun k =>
        pure (pke.encrypt pk msg u, k)) := by
  have e : (touchMsg (C := C) (K := K) msg *> pure (h msg) :
      StateT (TouchState M C K) ProbComp K) >>=
        (fun k => pure (pke.encrypt pk msg (g msg), k))
      = (touchMsg msg *> pure (g msg)) >>= fun u =>
          pure (h msg) >>= fun k => pure (pke.encrypt pk msg u, k) := by
    simp only [seqRight_eq_bind, bind_assoc, pure_bind]
  rw [e]
  exact tabRel_bind (tabRel_coin g h pke pk sk msg) fun u =>
    tabRel_bind (tabRel_keyQuery g h (flagOf pke pk sk g) msg) fun k =>
      tabRel_pure g h (flagOf pke pk sk g) (pke.encrypt pk msg u, k)

omit [DecidableEq C] [SampleableType R] [SampleableType K] in
lemma tabRel_chal (g : M → R) (h : M → K) (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C)
    (pk : PK) (sk : SK) :
    TabRel g h (flagOf pke pk sk g)
      (encChal pke pk g fun msg _ => touchMsg msg *> pure (h msg)) (touchChal pke pk sk) := by
  unfold encChal touchChal
  exact tabRel_bind (tabRel_liftM g h _ ($ᵗ M : ProbComp M)) fun msg =>
    tabRel_chal_msg g h pke pk sk msg

/-- The coin, key and decapsulation handlers of the eager and flagged IND-CCA experiments are
related pointwise, so the handler run on any adversary computation is related. -/
lemma tabRel_ccaHandler (g : M → R) (h : M → K) (π : TouchState M C K → FlagState C K)
    {coinE : M → StateT (TouchState M C K) ProbComp R}
    {keyE : M → StateT (TouchState M C K) ProbComp K}
    {decE : C → StateT (TouchState M C K) ProbComp (Option K)}
    {coinF : M → StateT (FlagState C K) (OracleComp (TouchSpec M R K)) R}
    {keyF : M → StateT (FlagState C K) (OracleComp (TouchSpec M R K)) K}
    {decF : C → StateT (FlagState C K) (OracleComp (TouchSpec M R K)) (Option K)}
    (hcoin : ∀ msg, TabRel g h π (coinE msg) (coinF msg))
    (hkey : ∀ msg, TabRel g h π (keyE msg) (keyF msg))
    (hdec : ∀ c, TabRel g h π (decE c) (decF c))
    {pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C} {prf : PRFScheme KPRF C K}
    {β : Type} (oa : OracleComp (IND_CCA_oracleSpec (uKEM pke prf)) β) :
    TabRel g h π (simulateQ (ccaHandler coinE keyE decE) oa)
      (simulateQ (ccaHandler coinF keyF decF) oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp only [simulateQ_pure]; exact tabRel_pure g h π a
  | query_bind t oa ih =>
    have hH : TabRel g h π (ccaHandler coinE keyE decE t) (ccaHandler coinF keyF decF t) := by
      rcases t with ((n | (msg | msg)) | c)
      · exact tabRel_liftM g h π (unifSpec.query n)
      · exact hcoin msg
      · exact hkey msg
      · exact hdec c
    simp only [simulateQ_bind, simulateQ_spec_query]
    exact tabRel_bind hH ih

omit [DecidableEq M] [SampleableType M] [SampleableType R] [SampleableType K] in
lemma tabRel_post (g : M → R) (h : M → K) (π : TouchState M C K → FlagState C K)
    {decE : C → StateT (TouchState M C K) ProbComp (Option K)}
    {decF : C → StateT (FlagState C K) (OracleComp (TouchSpec M R K)) (Option K)}
    (hdec : ∀ c, TabRel g h π (decE c) (decF c)) (cStar : C) (c : C) :
    TabRel g h π (if c = cStar then pure none else decE c)
      (if c = cStar then pure none else decF c) := by
  split_ifs
  · exact tabRel_pure g h π none
  · exact hdec c

lemma tabRel_ccaExp (g : M → R) (h : M → K) (π : TouchState M C K → FlagState C K) (pk : PK)
    {coinE : M → StateT (TouchState M C K) ProbComp R}
    {keyE : M → StateT (TouchState M C K) ProbComp K}
    {decE : C → StateT (TouchState M C K) ProbComp (Option K)}
    {chalE : StateT (TouchState M C K) ProbComp (C × K)}
    {coinF : M → StateT (FlagState C K) (OracleComp (TouchSpec M R K)) R}
    {keyF : M → StateT (FlagState C K) (OracleComp (TouchSpec M R K)) K}
    {decF : C → StateT (FlagState C K) (OracleComp (TouchSpec M R K)) (Option K)}
    {chalF : StateT (FlagState C K) (OracleComp (TouchSpec M R K)) (C × K)}
    (hcoin : ∀ msg, TabRel g h π (coinE msg) (coinF msg))
    (hkey : ∀ msg, TabRel g h π (keyE msg) (keyF msg))
    (hdec : ∀ c, TabRel g h π (decE c) (decF c))
    (hchal : TabRel g h π chalE chalF)
    {pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C} {prf : PRFScheme KPRF C K}
    (adv : IND_CCA_Adversary (uKEM pke prf)) :
    TabRel g h π (ccaExp (m := StateT (TouchState M C K) ProbComp) pk coinE keyE decE chalE adv)
      (ccaExp (m := StateT (FlagState C K) (OracleComp (TouchSpec M R K))) pk coinF keyF decF
        chalF adv) := by
  unfold ccaExp
  refine tabRel_bind (tabRel_ccaHandler g h π hcoin hkey hdec _) fun st => ?_
  refine tabRel_bind (tabRel_liftM g h π _) fun b => ?_
  refine tabRel_bind hchal fun ca => ?_
  rcases ca with ⟨cStar, kReal⟩
  refine tabRel_bind (tabRel_liftM g h π _) fun kRand => ?_
  refine tabRel_bind (tabRel_ccaHandler g h π hcoin hkey (tabRel_post g h π hdec cStar) _)
    fun b' => ?_
  exact tabRel_pure g h π _

lemma tabRel_flagExp (g : M → R) (h : M → K)
    (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C) {prf : PRFScheme KPRF C K}
    (pk : PK) (sk : SK) (adv : IND_CCA_Adversary (uKEM pke prf)) :
    TabRel g h (flagOf pke pk sk g)
      (ccaExp (m := StateT (TouchState M C K) ProbComp) pk (fun msg => touchMsg msg *> pure (g msg))
        (fun msg => touchMsg msg *> pure (h msg))
        (fun c => touchDec pke sk c *> decapsOf pke g pk sk (fun msg => pure (h msg))
          (fun c' => liftCache ((C →ₒ K).randomOracle c')) c)
        (encChal pke pk g fun msg _ => touchMsg msg *> pure (h msg)) adv)
      (flagExp pke pk sk adv) := by
  unfold flagExp
  exact tabRel_ccaExp g h (flagOf pke pk sk g) pk (fun msg => tabRel_coin g h pke pk sk msg)
    (fun msg => tabRel_key g h pke pk sk msg) (fun c => tabRel_dec g h pke pk sk c)
    (tabRel_chal g h pke pk sk) adv

/-- The flagged run: sample the key pair inside the oracle computation, run the flagged experiment
from the empty cache with the flag unset, and return the game bit with the final flag. -/
@[expose]
noncomputable def flaggedRun (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C)
    {prf : PRFScheme KPRF C K} (adv : IND_CCA_Adversary (uKEM pke prf)) :
    OracleComp (TouchSpec M R K) (Bool × Bool) := do
  let (pk, sk) ← liftM pke.keygen
  let (b, s) ← (flagExp pke pk sk adv).run ((∅ : (C →ₒ K).QueryCache), false)
  pure (b, s.2)

/-- The flagged experiment from the empty state, simulated by `g` and `h`, is the eager experiment
with the flag read off its final touch state. -/
lemma flagExp_run_simulate (g : M → R) (h : M → K)
    (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C) (pk : PK) (sk : SK)
    (adv : IND_CCA_Adversary (uKEM pke prf)) :
    simulateQ (tableImpl g h) ((flagExp pke pk sk adv).run ((∅ : (C →ₒ K).QueryCache), false)) =
      (fun p => (p.1, flagOf pke pk sk g p.2)) <$>
        (ccaExp (m := StateT (TouchState M C K) ProbComp) pk
          (fun msg => touchMsg msg *> pure (g msg))
          (fun msg => touchMsg msg *> pure (h msg))
          (fun c => touchDec pke sk c *> decapsOf pke g pk sk (fun msg => pure (h msg))
            (fun c' => liftCache ((C →ₒ K).randomOracle c')) c)
          (encChal pke pk g fun msg _ => touchMsg msg *> pure (h msg)) adv).run
          ((∅ : (C →ₒ K).QueryCache), ([] : List M)) :=
  tabRel_flagExp g h pke pk sk adv (∅, [])

/-- Step 1: the logged game is the flagged run simulated by fixed tables `g` and `h` drawn
uniformly, which is exact, so the flag is a function of the simulated oracle computation. -/
theorem loggedFallbackRun_eq_tabled [Fintype M] (adv : IND_CCA_Adversary (uKEM pke prf)) :
    loggedFallbackRun adv =
      ($ᵗ (M → R) : ProbComp (M → R)) >>= fun g =>
        ($ᵗ (M → K) : ProbComp (M → K)) >>= fun h =>
          simulateQ (tableImpl g h) (flaggedRun pke adv) := by
  unfold loggedFallbackRun flaggedRun
  simp only [simulateQ_bind, simulateQ_tableImpl_liftM_touch]
  congr 1
  funext g
  congr 1
  funext h
  congr 1
  funext kp
  obtain ⟨pk, sk⟩ := kp
  rw [flagExp_run_simulate g h pke pk sk adv, map_eq_bind_pure_comp, bind_assoc]
  congr 1

/-- Weight of a touch query: one for a coin query, zero otherwise. -/
@[expose]
def coinWeight : ℕ ⊕ M ⊕ M → ℕ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 0

/-- Key queries answered by the fixed key table `h`; uniform and coin queries stay oracle calls. -/
@[expose]
noncomputable def keyFixImpl (h : M → K) :
    QueryImpl (TouchSpec M R K) (OracleComp (unifSpec + (M →ₒ R))) :=
  ⟨fun t => match t with
    | Sum.inl n => HasQuery.query (spec := unifSpec + (M →ₒ R))
        (m := OracleComp (unifSpec + (M →ₒ R))) (Sum.inl n)
    | Sum.inr (Sum.inl msg) => HasQuery.query (spec := unifSpec + (M →ₒ R))
        (m := OracleComp (unifSpec + (M →ₒ R))) (Sum.inr msg)
    | Sum.inr (Sum.inr msg) => pure (h msg)⟩

section keyFixImpl

omit [DecidableEq M] [SampleableType M] [SampleableType R] [SampleableType K]

/-- `keyFixImpl h` forwards a uniform query. -/
lemma keyFixImpl_apply_inl (h : M → K) (n : ℕ) :
    keyFixImpl (R := R) h (Sum.inl n) = HasQuery.query (spec := unifSpec + (M →ₒ R))
      (m := OracleComp (unifSpec + (M →ₒ R))) (Sum.inl n) := rfl

/-- `keyFixImpl h` forwards a coin query. -/
lemma keyFixImpl_apply_inr_inl (h : M → K) (msg : M) :
    keyFixImpl (R := R) h (Sum.inr (Sum.inl msg)) = HasQuery.query
      (spec := unifSpec + (M →ₒ R)) (m := OracleComp (unifSpec + (M →ₒ R))) (Sum.inr msg) := rfl

/-- `keyFixImpl h` answers a key query from the table `h`. -/
lemma keyFixImpl_apply_inr_inr (h : M → K) (msg : M) :
    keyFixImpl (R := R) h (Sum.inr (Sum.inr msg)) = pure (h msg) := rfl

end keyFixImpl

/-- Per-key-pair decryption failure probability, maximized over messages as in `deltaCorrect`. -/
@[expose]
noncomputable def failProb (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C)
    (pk : PK) (sk : SK) : ℝ≥0∞ :=
  ⨆ msg : M, Pr{let r ← $ᵗ R}[pke.decrypt sk (pke.encrypt pk msg r) ≠ some msg]

/-- The flagged game for a fixed key pair, started from the empty flag state; outputs the
decapsulation result and the flag. -/
@[expose]
noncomputable def flaggedBody (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C)
    (pk : PK) (sk : SK) (adv : IND_CCA_Adversary (uKEM pke prf)) :
    OracleComp (TouchSpec M R K) (Bool × Bool) := do
  let (b, s) ← (flagExp pke pk sk adv).run ((∅ : (C →ₒ K).QueryCache), false)
  pure (b, s.2)

/-- A flag-state computation makes at most `n` coin queries from every flag state. -/
@[expose]
def CoinQB {α : Type} (x : StateT (FlagState C K) (OracleComp (TouchSpec M R K)) α) (n : ℕ) :
    Prop :=
  ∀ s : FlagState C K, IsQueryBoundP (x.run s) (fun t => coinWeight t = 1) n

omit [DecidableEq M] [SampleableType M] in
theorem coinWeight_ite (t : ℕ ⊕ M ⊕ M) : (if coinWeight t = 1 then 1 else 0) = coinWeight t := by
  rcases t with n | m | m <;> simp [coinWeight]

omit [SampleableType R] [SampleableType K] in
omit [DecidableEq M] [SampleableType M] in
theorem isChargeBound_coinWeight_of_queryBoundP {α : Type}
    {oa : OracleComp (TouchSpec M R K) α} {n : ℕ}
    (h : IsQueryBoundP oa (fun t => coinWeight t = 1) n) :
    PFunctor.FreeM.IsChargeBound oa coinWeight n := by
  rw [isQueryBoundP_iff_isChargeBound] at h
  exact h.mono_charge fun t => (coinWeight_ite t).ge

omit [DecidableEq M] [SampleableType M] [SampleableType R] [SampleableType K] in
theorem isQueryBoundP_liftM_coin {α : Type} (oa : ProbComp α) :
    IsQueryBoundP (liftM oa : OracleComp (TouchSpec M R K) α) (fun t => coinWeight t = 1) 0 := by
  induction oa using OracleComp.inductionOn with
  | pure a => trivial
  | query_bind n k ih =>
    simp only [liftM_bind]
    exact isQueryBoundP_bind_zero _ _
      ((isQueryBoundP_query_iff (spec := TouchSpec M R K) _ (.inl n) 0).2 fun h => by
        simp [coinWeight] at h) ih

omit [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K] in
theorem coinQB_pure {α : Type} (a : α) :
    CoinQB (pure a : StateT (FlagState C K) (OracleComp (TouchSpec M R K)) α) 0 := by
  intro s
  rw [StateT.run_pure]
  trivial

omit [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K] in
theorem coinQB_mono {α : Type} {x : StateT (FlagState C K) (OracleComp (TouchSpec M R K)) α}
    {n m : ℕ} (hx : CoinQB x n) (h : n ≤ m) : CoinQB x m :=
  fun s => (hx s).mono h

omit [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K] in
theorem coinQB_bind {α β : Type}
    {x : StateT (FlagState C K) (OracleComp (TouchSpec M R K)) α}
    {f : α → StateT (FlagState C K) (OracleComp (TouchSpec M R K)) β} {n m : ℕ}
    (hx : CoinQB x n) (hf : ∀ a, CoinQB (f a) m) : CoinQB (x >>= f) (n + m) := by
  intro s
  rw [StateT.run_bind]
  exact isQueryBoundP_bind (hx s) fun p _ => hf p.1 p.2

omit [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K] in
theorem coinQB_map {α β : Type} (g : α → β)
    {x : StateT (FlagState C K) (OracleComp (TouchSpec M R K)) α} {n : ℕ} (hx : CoinQB x n) :
    CoinQB (g <$> x) n := by
  intro s
  rw [StateT.run_map, ← bind_pure_comp]
  exact isQueryBoundP_bind_le (m := 0) (k := n) (hx s) (fun _ _ => trivial) (by simp)

omit [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K] in
theorem coinQB_liftProb {α : Type} (oa : ProbComp α) :
    CoinQB (liftM oa : StateT (FlagState C K) (OracleComp (TouchSpec M R K)) α) 0 := by
  intro s
  simp only [StateT.run_lift, liftM, monadLift, MonadLift.monadLift,
    liftComp_bind, liftComp_pure]
  apply isQueryBoundP_bind_zero
  · exact isQueryBoundP_liftM_coin oa
  · intro _
    exact trivial

omit [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K] in
theorem coinQB_simulateQ {ι₀ : Type} {spec₀ : OracleSpec ι₀} {α : Type}
    (impl : QueryImpl spec₀ (StateT (FlagState C K) (OracleComp (TouchSpec M R K))))
    {oa : OracleComp spec₀ α} {p : ι₀ → Prop} [DecidablePred p] {n : ℕ}
    (h : IsQueryBoundP oa p n)
    (hp : ∀ t, p t → CoinQB (impl t) 1) (hnp : ∀ t, ¬p t → CoinQB (impl t) 0) :
    CoinQB (simulateQ impl oa) n := by
  classical
  intro s
  refine IsQueryBoundP.simulateQ_run_StateT_of_step h (fun t s' => ?_) s
  by_cases ht : p t
  · simpa [ht] using hp t ht s'
  · simpa [ht] using hnp t ht s'

theorem coinQB_ccaSim {β : Type}
    (coin : M → StateT (FlagState C K) (OracleComp (TouchSpec M R K)) R)
    (hk : M → StateT (FlagState C K) (OracleComp (TouchSpec M R K)) K)
    (d : C → StateT (FlagState C K) (OracleComp (TouchSpec M R K)) (Option K))
    (hcoin : ∀ msg, CoinQB (coin msg) 1) (hkey : ∀ msg, CoinQB (hk msg) 1)
    (hd : ∀ c, CoinQB (d c) 1)
    {oa : OracleComp (IND_CCA_oracleSpec (uKEM pke prf)) β} {n : ℕ}
    (h : IsQueryBoundP oa (fun t => t matches .inl (.inr _) ∨ t matches .inr _) n) :
    CoinQB (simulateQ (ccaHandler coin hk d) oa) n := by
  classical
  refine coinQB_simulateQ (ccaHandler coin hk d) h (fun t ht => ?_) (fun t ht => ?_)
  · rcases t with (n' | m | m) | c
    · simp at ht
    · exact hcoin m
    · exact hkey m
    · exact hd c
  · rcases t with (n' | m | m) | c
    · exact coinQB_liftProb (unifSpec.query n')
    · simp at ht
    · simp at ht
    · simp at ht

theorem coinQB_ccaExp (pk : PK)
    (coin : M → StateT (FlagState C K) (OracleComp (TouchSpec M R K)) R)
    (hk : M → StateT (FlagState C K) (OracleComp (TouchSpec M R K)) K)
    (d : C → StateT (FlagState C K) (OracleComp (TouchSpec M R K)) (Option K))
    (chal : StateT (FlagState C K) (OracleComp (TouchSpec M R K)) (C × K))
    (adv : IND_CCA_Adversary (uKEM pke prf)) {qH₁ qD₁ qH₂ qD₂ : ℕ}
    (hq : IND_CCA_MakesAtMostQueries adv qH₁ qD₁ qH₂ qD₂)
    (hcoin : ∀ msg, CoinQB (coin msg) 1) (hkey : ∀ msg, CoinQB (hk msg) 1)
    (hdec : ∀ c, CoinQB (d c) 1) (hchal : CoinQB chal 1) :
    CoinQB (ccaExp (m := StateT (FlagState C K) (OracleComp (TouchSpec M R K))) pk coin hk d
      chal adv) (qH₁ + qD₁ + 1 + qH₂ + qD₂) := by
  classical
  unfold ccaExp
  refine coinQB_mono (coinQB_bind (m := 0 + (1 + (0 + (qH₂ + qD₂ + 0))))
    (coinQB_ccaSim coin hk d hcoin hkey hdec ((hq.1 pk).1.or (hq.1 pk).2)) fun st => ?_) (by omega)
  refine coinQB_bind (m := 1 + (0 + (qH₂ + qD₂ + 0))) (coinQB_liftProb _) fun b => ?_
  refine coinQB_bind (m := 0 + (qH₂ + qD₂ + 0)) hchal fun ck => ?_
  obtain ⟨cStar, kReal⟩ := ck
  have hpost : ∀ (c₀ : C) (k : K),
      CoinQB (simulateQ (ccaHandler coin hk (fun c => if c = c₀ then pure none else d c))
        (adv.postChallenge st c₀ k)) (qH₂ + qD₂) := by
    intro c₀ k
    refine coinQB_ccaSim coin hk (fun c => if c = c₀ then pure none else d c) hcoin hkey ?_
      ((hq.2 st c₀ k).1.or (hq.2 st c₀ k).2)
    intro c
    show CoinQB (if c = c₀ then pure none else d c) 1
    split_ifs
    · exact coinQB_mono (coinQB_pure none) (Nat.zero_le _)
    · exact hdec c
  refine coinQB_bind (m := qH₂ + qD₂ + 0) (coinQB_liftProb _) fun kRand => ?_
  refine coinQB_bind (m := 0) (hpost _ _) fun b' => coinQB_pure _

omit [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K] in
theorem coinQB_touchCoin (pk : PK) (sk : SK) (msg : M) :
    CoinQB
      (touchCoin pke pk sk msg : StateT (FlagState C K) (OracleComp (TouchSpec M R K)) R) 1 := by
  intro s
  exact isQueryBoundP_bind (n := 1) (m := 0)
    ((isQueryBoundP_query_iff (spec := TouchSpec M R K) (fun t => coinWeight t = 1)
      (Sum.inr (Sum.inl msg)) 1).2 fun _ => Nat.one_pos) fun _ _ => trivial

omit [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K] in
theorem coinQB_keyQuery (msg : M) :
    CoinQB (keyQuery msg : StateT (FlagState C K) (OracleComp (TouchSpec M R K)) K) 0 := by
  intro s
  exact isQueryBoundP_bind_zero _ _
    ((isQueryBoundP_query_iff (spec := TouchSpec M R K) (fun t => coinWeight t = 1)
      (Sum.inr (Sum.inr msg)) 0).2 fun h => absurd h (by simp [coinWeight]))
    fun _ => trivial

omit [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K] in
theorem coinQB_touchKey (pk : PK) (sk : SK) (msg : M) :
    CoinQB
      (touchKey pke pk sk msg : StateT (FlagState C K) (OracleComp (TouchSpec M R K)) K) 1 := by
  unfold touchKey
  exact coinQB_bind (m := 0) (coinQB_touchCoin pk sk msg) fun _ => coinQB_keyQuery msg

omit [DecidableEq M] [SampleableType M] [SampleableType R] in
theorem coinQB_touchFallback (c : C) :
    CoinQB (touchFallback c : StateT (FlagState C K) (OracleComp (TouchSpec M R K)) K) 0 := by
  intro s
  exact isQueryBoundP_bind_zero _ _ (isQueryBoundP_liftM_coin _) fun ⟨_, _⟩ => trivial

omit [DecidableEq C] [SampleableType R] [SampleableType K] in
theorem coinQB_touchChal (pk : PK) (sk : SK) :
    CoinQB
      (touchChal pke pk sk : StateT (FlagState C K) (OracleComp (TouchSpec M R K)) (C × K)) 1 := by
  unfold touchChal
  exact coinQB_bind (m := 0 + (1 + (0 + 0))) (coinQB_liftProb _) fun msg =>
    coinQB_bind (m := 0 + 0) (coinQB_touchCoin pk sk msg) fun u =>
      coinQB_bind (m := 0) (coinQB_keyQuery msg) fun k => coinQB_pure _

omit [SampleableType M] [SampleableType R] in
theorem coinQB_touchDecap (pk : PK) (sk : SK) (c : C) :
    CoinQB
      (touchDecap pke pk sk touchFallback c :
        StateT (FlagState C K) (OracleComp (TouchSpec M R K)) (Option K)) 1 := by
  unfold touchDecap
  split
  · exact coinQB_mono (coinQB_map _ (coinQB_touchFallback c)) (Nat.zero_le _)
  · rename_i msg _
    refine coinQB_bind (m := 0) (coinQB_touchCoin pk sk msg) fun u => ?_
    split
    · exact coinQB_map _ (coinQB_keyQuery msg)
    · exact coinQB_map _ (coinQB_touchFallback c)

theorem coinQB_flagExp (pk : PK) (sk : SK) (adv : IND_CCA_Adversary (uKEM pke prf))
    {qH₁ qD₁ qH₂ qD₂ : ℕ} (hq : IND_CCA_MakesAtMostQueries adv qH₁ qD₁ qH₂ qD₂) :
    CoinQB (flagExp pke pk sk adv) (qH₁ + qD₁ + 1 + qH₂ + qD₂) := by
  unfold flagExp
  exact coinQB_ccaExp pk (touchCoin pke pk sk) (touchKey pke pk sk)
    (touchDecap pke pk sk touchFallback) (touchChal pke pk sk) adv hq
    (coinQB_touchCoin pk sk) (coinQB_touchKey pk sk) (coinQB_touchDecap pk sk)
    (coinQB_touchChal pk sk)

/-- Step 3: the flagged game makes at most `qH₁ + qD₁ + 1 + qH₂ + qD₂` coin queries. -/
theorem flaggedBody_coinCharge (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C)
    (pk : PK) (sk : SK) (adv : IND_CCA_Adversary (uKEM pke prf))
    {qH₁ qD₁ qH₂ qD₂ : ℕ} (hq : IND_CCA_MakesAtMostQueries adv qH₁ qD₁ qH₂ qD₂) :
    PFunctor.FreeM.IsChargeBound (flaggedBody pke pk sk adv) coinWeight
      (qH₁ + qD₁ + 1 + qH₂ + qD₂) := by
  refine isChargeBound_coinWeight_of_queryBoundP ?_
  unfold flaggedBody
  exact isQueryBoundP_bind (m := 0)
    (coinQB_flagExp pk sk adv hq ((∅ : (C →ₒ K).QueryCache), false))
    fun p _ => by
      rcases p with ⟨b, s⟩
      trivial

/-- Every answer cached by the coin oracle agrees with the coin table `g`. -/
@[expose]
def f4aGood (g : M → R) (cc : (M →ₒ R).QueryCache) : Prop :=
  ∀ (t : M) (v : R), cc t = some v → v = g t

omit [DecidableEq M] [SampleableType M] [SampleableType R] in
theorem f4a_empty (g : M → R) : f4aGood g (∅ : (M →ₒ R).QueryCache) := by
  intro t v hv
  simp at hv

omit [SampleableType M] [SampleableType R] in
theorem f4a_cacheQuery {g : M → R} {cc : (M →ₒ R).QueryCache} (hg : f4aGood g cc) (t : M) :
    f4aGood g (cc.cacheQuery t (g t)) := by
  intro t' v hv
  by_cases htt : t' = t
  · subst htt
    simp at hv
    exact hv.symm
  · have hv' : cc t' = some v := by simpa [htt] using hv
    exact hg t' v hv'

omit [SampleableType M] [SampleableType R] in
theorem f4a_withCaching {g : M → R} {cc : (M →ₒ R).QueryCache} (hg : f4aGood g cc) (t : M) :
    ∀ w ∈ support (((((QueryImpl.ofFn g).liftTarget ProbComp).withCaching) t).run cc),
      w.1 = g t ∧ f4aGood g w.2 := by
  intro w hw
  cases hc : cc t with
  | some v =>
    rw [QueryImpl.withCaching_run_some _ hc, support_pure, Set.mem_singleton_iff] at hw
    subst hw
    exact ⟨hg t v hc, hg⟩
  | none =>
    rw [QueryImpl.withCaching_run_none _ hc, support_map] at hw
    obtain ⟨u, hu, rfl⟩ := hw
    have hlift : ((QueryImpl.ofFn g).liftTarget ProbComp) t = pure (g t) := rfl
    have hu' : u = g t := by
      rw [hlift, support_pure, Set.mem_singleton_iff] at hu
      exact hu
    subst hu'
    exact ⟨rfl, f4a_cacheQuery hg _⟩

omit [SampleableType M] [SampleableType R] in
theorem f4a_hash {g : M → R} {cc : (M →ₒ R).QueryCache} (hg : f4aGood g cc) (msg : M) :
    ∀ w ∈ support (fixedTableLoggedRun
        (HasQuery.query (spec := unifSpec + (M →ₒ R)) (m := OracleComp (unifSpec + (M →ₒ R)))
          (Sum.inr msg)) g cc),
      w.1.1 = g msg ∧ w.1.2 = [⟨msg, g msg⟩] ∧ f4aGood g w.2 := by
  intro w hw
  simp only [HasQuery.instOfMonadLift_query] at hw
  rw [fixedTableLoggedRun_hashQuery, support_map] at hw
  obtain ⟨p, hp, rfl⟩ := hw
  obtain ⟨h1, h2⟩ := f4a_withCaching hg msg p hp
  exact ⟨h1, by simp [h1], h2⟩

omit [SampleableType M] [SampleableType R] in
theorem f4a_pure {α : Type} (a : α) (g : M → R) (cc : (M →ₒ R).QueryCache) :
    fixedTableLoggedRun (pure a : OracleComp (unifSpec + (M →ₒ R)) α) g cc =
      pure ((a, []), cc) := by
  simp [fixedTableLoggedRun]

/-- Uniform queries of `TouchSpec`, as calls into the sum spec `unifSpec + (M →ₒ R)`. -/
@[expose, simps -isSimp]
def f4aUniform : QueryImpl unifSpec (OracleComp (unifSpec + (M →ₒ R))) :=
  ⟨fun n => liftM ((unifSpec + (M →ₒ R)).query (Sum.inl n))⟩

omit [SampleableType M] [SampleableType R] in
theorem f4a_uniformPassive {β : Type} (g : M → R) (oa : ProbComp β) :
    ∀ (cc : (M →ₒ R).QueryCache) (w : (β × QueryLog (M →ₒ R)) × (M →ₒ R).QueryCache),
      w ∈ support (fixedTableLoggedRun (simulateQ (f4aUniform (M := M) (R := R)) oa) g cc) →
        w.1.2 = [] ∧ w.2 = cc := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro cc w hw
    rw [simulateQ_pure, f4a_pure, support_pure, Set.mem_singleton_iff] at hw
    subst hw
    exact ⟨rfl, rfl⟩
  | query_bind n k ih =>
    intro cc w hw
    rw [simulateQ_bind, simulateQ_spec_query, fixedTableLoggedRun_bind,
      mem_support_bind_iff] at hw
    obtain ⟨p, hp, hw⟩ := hw
    rw [f4aUniform_apply,
      fixedTableLoggedRun_uniformQuery, support_map] at hp
    obtain ⟨u, _, rfl⟩ := hp
    rw [support_map] at hw
    obtain ⟨q, hq, rfl⟩ := hw
    obtain ⟨h1, h2⟩ := ih u cc q hq
    exact ⟨by simp [h1], h2⟩

omit [DecidableEq M] [SampleableType M] [SampleableType R] [SampleableType K] in
theorem f4a_keyLift {β : Type} (h : M → K) (oa : ProbComp β) :
    simulateQ (keyFixImpl h) (liftM oa : OracleComp (TouchSpec M R K) β) =
      simulateQ (f4aUniform (M := M) (R := R)) oa :=
  QueryImpl.simulateQ_liftM_eq_of_query (keyFixImpl h) (f4aUniform (M := M) (R := R))
    (fun _ => rfl) oa

omit [SampleableType K] in
omit [SampleableType M] [SampleableType R] in
theorem f4a_liftPassive {β : Type} (h : M → K) (g : M → R) (oa : ProbComp β)
    (cc : (M →ₒ R).QueryCache)
    (w : (β × QueryLog (M →ₒ R)) × (M →ₒ R).QueryCache)
    (hw : w ∈ support (fixedTableLoggedRun
      (simulateQ (keyFixImpl h) (liftM oa : OracleComp (TouchSpec M R K) β)) g cc)) :
    w.1.2 = [] ∧ w.2 = cc := by
  rw [f4a_keyLift] at hw
  exact f4a_uniformPassive g oa cc w hw

omit [SampleableType M] [SampleableType R] in
theorem f4a_memAppendLeft {log₁ log₂ : QueryLog (M →ₒ R)} {t : M}
    (h : t ∈ freshKeysOfLog log₁) : t ∈ freshKeysOfLog (log₁ ++ log₂) := by
  rw [mem_freshKeysOfLog] at h ⊢
  obtain ⟨q, hq, hqt⟩ := h
  exact ⟨q, List.mem_append_left _ hq, hqt⟩

omit [SampleableType M] [SampleableType R] in
theorem f4a_memAppendRight {log₁ log₂ : QueryLog (M →ₒ R)} {t : M}
    (h : t ∈ freshKeysOfLog log₂) : t ∈ freshKeysOfLog (log₁ ++ log₂) := by
  rw [mem_freshKeysOfLog] at h ⊢
  obtain ⟨q, hq, hqt⟩ := h
  exact ⟨q, List.mem_append_right _ hq, hqt⟩

omit [DecidableEq M] [SampleableType M] [SampleableType R] [SampleableType K] in
theorem f4a_keyCoin (h : M → K) (msg : M) :
    simulateQ (keyFixImpl h)
      (HasQuery.query (spec := TouchSpec M R K) (m := OracleComp (TouchSpec M R K))
        (Sum.inr (Sum.inl msg))) =
      HasQuery.query (spec := unifSpec + (M →ₒ R))
        (m := OracleComp (unifSpec + (M →ₒ R))) (Sum.inr msg) := by
  simp only [HasQuery.instOfMonadLift_query, simulateQ_spec_query]
  rfl

omit [DecidableEq M] [SampleableType M] [SampleableType R] [SampleableType K] in
theorem f4a_keyKey (h : M → K) (msg : M) :
    simulateQ (keyFixImpl h)
      (HasQuery.query (spec := TouchSpec M R K) (m := OracleComp (TouchSpec M R K))
        (Sum.inr (Sum.inr msg))) = pure (h msg) := by
  simp only [HasQuery.instOfMonadLift_query, simulateQ_spec_query]
  rfl

/-- The flag invariant: from a good coin cache `cc` and flag state `s`, every fixed-table run of
`x` keeps the coin cache good, and a true flag at the output is either already set in `s` or
witnessed by a logged message that is bad under the coin table `g`. -/
@[expose]
def FlagTrace (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C) (pk : PK) (sk : SK)
    (g : M → R) (h : M → K) {α : Type}
    (x : StateT (FlagState C K) (OracleComp (TouchSpec M R K)) α) : Prop :=
  ∀ (s : FlagState C K) (cc : (M →ₒ R).QueryCache), f4aGood g cc →
    ∀ z ∈ support (fixedTableLoggedRun (simulateQ (keyFixImpl h) (x.run s)) g cc),
      f4aGood g z.2 ∧ (z.1.1.2.2 = true → s.2 = true ∨
        ∃ t ∈ freshKeysOfLog z.1.2, pke.decrypt sk (pke.encrypt pk t (g t)) ≠ some t)

omit [SampleableType K] in
omit [DecidableEq C] [SampleableType M] [SampleableType R] in
theorem flagTrace_pure (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C) (pk : PK) (sk : SK)
    (g : M → R) (h : M → K) {α : Type} (a : α) :
    FlagTrace pke pk sk g h (pure a : StateT (FlagState C K) (OracleComp (TouchSpec M R K)) α) := by
  intro s cc hcc z hz
  rw [StateT.run_pure, simulateQ_pure, f4a_pure, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  exact ⟨hcc, fun hf => Or.inl hf⟩

omit [SampleableType K] in
omit [DecidableEq C] [SampleableType M] [SampleableType R] in
theorem flagTrace_bind (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C) (pk : PK) (sk : SK)
    (g : M → R) (h : M → K) {α β : Type}
    {x : StateT (FlagState C K) (OracleComp (TouchSpec M R K)) α}
    {f : α → StateT (FlagState C K) (OracleComp (TouchSpec M R K)) β}
    (hx : FlagTrace pke pk sk g h x) (hf : ∀ a, FlagTrace pke pk sk g h (f a)) :
    FlagTrace pke pk sk g h (x >>= f) := by
  intro s cc hcc z hz
  rw [StateT.run_bind, simulateQ_bind, fixedTableLoggedRun_bind, mem_support_bind_iff] at hz
  obtain ⟨p, hp, hz⟩ := hz
  rw [support_map] at hz
  obtain ⟨q, hq, rfl⟩ := hz
  obtain ⟨hgp, hfp⟩ := hx s cc hcc p hp
  obtain ⟨hgq, hfq⟩ := hf p.1.1.1 p.1.1.2 p.2 hgp q hq
  refine ⟨hgq, fun hflag => ?_⟩
  rcases hfq hflag with h1 | ⟨t, ht, hbad⟩
  · rcases hfp h1 with h2 | ⟨t, ht, hbad⟩
    · exact Or.inl h2
    · exact Or.inr ⟨t, f4a_memAppendLeft ht, hbad⟩
  · exact Or.inr ⟨t, f4a_memAppendRight ht, hbad⟩

omit [SampleableType K] in
omit [DecidableEq C] [SampleableType M] [SampleableType R] in
theorem flagTrace_map (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C) (pk : PK) (sk : SK)
    (g : M → R) (h : M → K) {α β : Type} (f : α → β)
    {x : StateT (FlagState C K) (OracleComp (TouchSpec M R K)) α}
    (hx : FlagTrace pke pk sk g h x) :
    FlagTrace pke pk sk g h (f <$> x) := by
  rw [map_eq_bind_pure_comp]
  exact flagTrace_bind pke pk sk g h hx fun a => flagTrace_pure pke pk sk g h (f a)

omit [SampleableType K] in
omit [DecidableEq C] [SampleableType M] [SampleableType R] in
theorem flagTrace_liftM_bind (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C) (pk : PK)
    (sk : SK) (g : M → R) (h : M → K) {α β : Type}
    (oc : FlagState C K → ProbComp β)
    (F : FlagState C K → β → α × FlagState C K)
    (hF : ∀ (s : FlagState C K) (b : β), (F s b).2.2 = s.2) :
    FlagTrace pke pk sk g h
      (fun s => (liftM (oc s) : OracleComp (TouchSpec M R K) β) >>= fun b => pure (F s b) :
        StateT (FlagState C K) (OracleComp (TouchSpec M R K)) α) := by
  intro s cc hcc z hz
  change z ∈ support (fixedTableLoggedRun (simulateQ (keyFixImpl h)
    ((liftM (oc s) : OracleComp (TouchSpec M R K) β) >>= fun b => pure (F s b))) g cc) at hz
  rw [simulateQ_bind, fixedTableLoggedRun_bind, mem_support_bind_iff] at hz
  obtain ⟨p, hp, hz⟩ := hz
  rw [simulateQ_pure, f4a_pure, support_map] at hz
  obtain ⟨q, hq, rfl⟩ := hz
  rw [support_pure, Set.mem_singleton_iff] at hq
  subst hq
  obtain ⟨hlog, hc⟩ := f4a_liftPassive h g (oc s) cc p hp
  refine ⟨?_, fun hflag => Or.inl ?_⟩
  · change f4aGood g p.2
    rw [hc]
    exact hcc
  · have h' : (F s p.1.1).2.2 = true := hflag
    rw [hF] at h'
    exact h'

omit [SampleableType K] in
omit [DecidableEq C] [SampleableType M] [SampleableType R] in
theorem flagTrace_liftProb (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C) (pk : PK)
    (sk : SK) (g : M → R) (h : M → K) {β : Type} (oa : ProbComp β) :
    FlagTrace pke pk sk g h
      (liftM oa : StateT (FlagState C K) (OracleComp (TouchSpec M R K)) β) :=
  by
    intro s cc hcc z hz
    have key : (liftM oa : StateT (FlagState C K) (OracleComp (TouchSpec M R K)) β).run s =
        OracleComp.liftComp (do let a ← oa; pure (a, s)) (TouchSpec M R K) := rfl
    rw [key] at hz
    simp only [liftComp_bind, liftComp_pure] at hz
    exact flagTrace_liftM_bind pke pk sk g h (fun _ => oa) (fun s b => (b, s))
      (fun _ _ => rfl) s cc hcc z hz

omit [SampleableType K] in
omit [DecidableEq C] [SampleableType M] [SampleableType R] in
theorem f4a_keyQuery_run_coin (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C) (pk : PK)
    (sk : SK) (g : M → R) (h : M → K) (msg : M) :
    FlagTrace pke pk sk g h
      (fun s => (HasQuery.query (spec := TouchSpec M R K) (m := OracleComp (TouchSpec M R K))
          (Sum.inr (Sum.inl msg)) >>= fun u => pure (u, (s.1, s.2 || decide
            (pke.decrypt sk (pke.encrypt pk msg u) ≠ some msg)))) :
        StateT (FlagState C K) (OracleComp (TouchSpec M R K)) R) := by
  intro s cc hcc z hz
  change z ∈ support (fixedTableLoggedRun (simulateQ (keyFixImpl h)
    (HasQuery.query (spec := TouchSpec M R K) (m := OracleComp (TouchSpec M R K))
      (Sum.inr (Sum.inl msg)) >>= fun u => pure (u, (s.1, s.2 || decide
        (pke.decrypt sk (pke.encrypt pk msg u) ≠ some msg))))) g cc) at hz
  rw [simulateQ_bind, f4a_keyCoin, fixedTableLoggedRun_bind, mem_support_bind_iff] at hz
  obtain ⟨p, hp, hz⟩ := hz
  rw [simulateQ_pure, f4a_pure, support_map] at hz
  obtain ⟨q, hq, rfl⟩ := hz
  rw [support_pure, Set.mem_singleton_iff] at hq
  subst hq
  obtain ⟨hu, hlog, hgood⟩ := f4a_hash hcc msg p hp
  refine ⟨hgood, fun hflag => ?_⟩
  have hf : (s.2 || decide (pke.decrypt sk (pke.encrypt pk msg p.1.1) ≠ some msg)) = true :=
    hflag
  rw [hu, Bool.or_eq_true, decide_eq_true_eq] at hf
  rcases hf with h1 | h1
  · exact Or.inl h1
  · refine Or.inr ⟨msg, ?_, h1⟩
    change msg ∈ freshKeysOfLog (p.1.2 ++ [])
    rw [mem_freshKeysOfLog]
    exact ⟨⟨msg, g msg⟩, by simp [hlog], rfl⟩

omit [SampleableType K] in
omit [DecidableEq C] [SampleableType M] [SampleableType R] in
theorem flagTrace_touchCoin (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C) (pk : PK)
    (sk : SK) (g : M → R) (h : M → K) (msg : M) :
    FlagTrace pke pk sk g h (touchCoin pke pk sk msg) :=
  f4a_keyQuery_run_coin pke pk sk g h msg

omit [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K] in
theorem flagTrace_keyQuery (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C) (pk : PK)
    (sk : SK) (g : M → R) (h : M → K) (msg : M) :
    FlagTrace pke pk sk g h
      (keyQuery msg : StateT (FlagState C K) (OracleComp (TouchSpec M R K)) K) := by
  intro s cc hcc z hz
  change z ∈ support (fixedTableLoggedRun (simulateQ (keyFixImpl h)
    (HasQuery.query (spec := TouchSpec M R K) (m := OracleComp (TouchSpec M R K))
      (Sum.inr (Sum.inr msg)) >>= fun k => pure (k, s))) g cc) at hz
  rw [simulateQ_bind, f4a_keyKey, pure_bind, simulateQ_pure, f4a_pure, support_pure,
    Set.mem_singleton_iff] at hz
  subst hz
  exact ⟨hcc, fun hf => Or.inl hf⟩

omit [SampleableType K] in
omit [DecidableEq C] [SampleableType M] [SampleableType R] in
theorem flagTrace_touchKey (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C) (pk : PK)
    (sk : SK) (g : M → R) (h : M → K) (msg : M) :
    FlagTrace pke pk sk g h (touchKey pke pk sk msg) :=
  flagTrace_bind pke pk sk g h (flagTrace_touchCoin pke pk sk g h msg)
    fun _ => flagTrace_keyQuery pke pk sk g h msg

omit [SampleableType M] [SampleableType R] in
theorem flagTrace_touchFallback (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C) (pk : PK)
    (sk : SK) (g : M → R) (h : M → K) (c : C) :
    FlagTrace pke pk sk g h
      (touchFallback c : StateT (FlagState C K) (OracleComp (TouchSpec M R K)) K) :=
  flagTrace_liftM_bind pke pk sk g h (fun s => ((C →ₒ K).randomOracle c).run s.1)
    (fun s b => (b.1, (b.2, s.2))) (fun _ _ => rfl)

omit [SampleableType K] in
omit [SampleableType M] [SampleableType R] in
theorem flagTrace_touchDecap (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C) (pk : PK)
    (sk : SK) (g : M → R) (h : M → K)
    (fb : C → StateT (FlagState C K) (OracleComp (TouchSpec M R K)) K)
    (hfb : ∀ c, FlagTrace pke pk sk g h (fb c)) (c : C) :
    FlagTrace pke pk sk g h (touchDecap pke pk sk fb c) := by
  unfold touchDecap
  split
  · exact flagTrace_map pke pk sk g h _ (hfb c)
  · rename_i msg _
    refine flagTrace_bind pke pk sk g h (flagTrace_touchCoin pke pk sk g h msg) fun u => ?_
    split
    · exact flagTrace_map pke pk sk g h _ (flagTrace_keyQuery pke pk sk g h msg)
    · exact flagTrace_map pke pk sk g h _ (hfb c)

omit [SampleableType K] in
omit [DecidableEq C] [SampleableType R] in
theorem flagTrace_touchChal (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C) (pk : PK)
    (sk : SK) (g : M → R) (h : M → K) :
    FlagTrace pke pk sk g h (touchChal pke pk sk) := by
  unfold touchChal
  refine flagTrace_bind pke pk sk g h (flagTrace_liftProb pke pk sk g h ($ᵗ M)) fun msg => ?_
  refine flagTrace_bind pke pk sk g h (flagTrace_touchCoin pke pk sk g h msg) fun u => ?_
  refine flagTrace_bind pke pk sk g h (flagTrace_keyQuery pke pk sk g h msg) fun k => ?_
  exact flagTrace_pure pke pk sk g h _

theorem flagTrace_ccaHandler (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C) (pk : PK)
    (sk : SK) (g : M → R) (h : M → K)
    {coin : M → StateT (FlagState C K) (OracleComp (TouchSpec M R K)) R}
    {hk : M → StateT (FlagState C K) (OracleComp (TouchSpec M R K)) K}
    {dec : C → StateT (FlagState C K) (OracleComp (TouchSpec M R K)) (Option K)}
    (hcoin : ∀ m, FlagTrace pke pk sk g h (coin m))
    (hkey : ∀ m, FlagTrace pke pk sk g h (hk m))
    (hdec : ∀ c, FlagTrace pke pk sk g h (dec c))
    (t : (IND_CCA_oracleSpec (uKEM pke prf)).Domain) :
    FlagTrace pke pk sk g h ((ccaHandler coin hk dec) t) := by
  rcases t with ((n | (m | m)) | c)
  · exact flagTrace_liftProb pke pk sk g h (unifSpec.query n)
  · exact hcoin m
  · exact hkey m
  · exact hdec c

omit [SampleableType K] in
omit [DecidableEq C] [SampleableType M] [SampleableType R] in
theorem flagTrace_simulateQ (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C) (pk : PK)
    (sk : SK) (g : M → R) (h : M → K) {ι : Type} {spec : OracleSpec ι}
    (impl : QueryImpl spec (StateT (FlagState C K) (OracleComp (TouchSpec M R K))))
    (himpl : ∀ t, FlagTrace pke pk sk g h (impl t)) {α : Type} (oa : OracleComp spec α) :
    FlagTrace pke pk sk g h (simulateQ impl oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    simp only [simulateQ_pure]
    exact flagTrace_pure pke pk sk g h a
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query]
    exact flagTrace_bind pke pk sk g h (himpl t) ih

theorem flagTrace_flagExp (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C) (pk : PK)
    (sk : SK) (g : M → R) (h : M → K) (adv : IND_CCA_Adversary (uKEM pke prf)) :
    FlagTrace pke pk sk g h (flagExp pke pk sk adv) := by
  unfold flagExp ccaExp
  refine flagTrace_bind pke pk sk g h (flagTrace_simulateQ pke pk sk g h
    (ccaHandler (touchCoin pke pk sk) (touchKey pke pk sk)
      (touchDecap pke pk sk touchFallback))
    (flagTrace_ccaHandler pke pk sk g h (fun m => flagTrace_touchCoin pke pk sk g h m)
      (fun m => flagTrace_touchKey pke pk sk g h m)
      (flagTrace_touchDecap pke pk sk g h touchFallback
        (flagTrace_touchFallback pke pk sk g h))) _) fun st => ?_
  refine flagTrace_bind pke pk sk g h (flagTrace_liftProb pke pk sk g h ($ᵗ Bool)) fun b => ?_
  refine flagTrace_bind pke pk sk g h (flagTrace_touchChal pke pk sk g h) fun p => ?_
  obtain ⟨cStar, kReal⟩ := p
  refine flagTrace_bind pke pk sk g h (flagTrace_liftProb pke pk sk g h ($ᵗ K)) fun kRand => ?_
  refine flagTrace_bind pke pk sk g h (flagTrace_simulateQ pke pk sk g h
    (ccaHandler (touchCoin pke pk sk) (touchKey pke pk sk)
      (fun c => if c = cStar then pure none else touchDecap pke pk sk touchFallback c))
    (flagTrace_ccaHandler pke pk sk g h (fun m => flagTrace_touchCoin pke pk sk g h m)
      (fun m => flagTrace_touchKey pke pk sk g h m) (fun c => by
        split
        · exact flagTrace_pure pke pk sk g h none
        · exact flagTrace_touchDecap pke pk sk g h touchFallback
            (flagTrace_touchFallback pke pk sk g h) c)) _) fun b' => ?_
  exact flagTrace_pure pke pk sk g h _

/-- Step 4a: in the fixed-table run of the key-simulated flagged game, a true flag comes with a
logged key whose coin is bad under the table `g`. -/
theorem flaggedBody_trace (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C)
    (pk : PK) (sk : SK) (adv : IND_CCA_Adversary (uKEM pke prf)) (g : M → R) (h : M → K) :
    ∀ z ∈ support (fixedTableLoggedRun (simulateQ (keyFixImpl h) (flaggedBody pke pk sk adv))
        g (∅ : (M →ₒ R).QueryCache)),
      z.1.1.2 = true →
        ∃ t ∈ freshKeysOfLog z.1.2, pke.decrypt sk (pke.encrypt pk t (g t)) ≠ some t := by
  intro z hz
  unfold flaggedBody at hz
  rw [simulateQ_bind, fixedTableLoggedRun_bind, mem_support_bind_iff] at hz
  obtain ⟨p, hp, hz⟩ := hz
  obtain ⟨⟨⟨b, s⟩, lg⟩, cc'⟩ := p
  dsimp only at hz
  rw [simulateQ_pure, f4a_pure, support_map] at hz
  obtain ⟨q, hq, rfl⟩ := hz
  rw [support_pure, Set.mem_singleton_iff] at hq
  subst hq
  obtain ⟨_, hF⟩ := flagTrace_flagExp pke pk sk g h adv ((∅ : (C →ₒ K).QueryCache), false)
    (∅ : (M →ₒ R).QueryCache) (f4a_empty g) _ hp
  intro hz1
  rcases hF hz1 with h0 | ⟨t, ht, hbad⟩
  · simp at h0
  · exact ⟨t, f4a_memAppendLeft ht, hbad⟩

/-- Step 4b bridge: the tabled run of the flagged game is the fixed-table run of its key-simulated
form, projected to its output. -/
theorem flaggedBody_tabled_eq (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C)
    (pk : PK) (sk : SK) (adv : IND_CCA_Adversary (uKEM pke prf)) (g : M → R) (h : M → K) :
    simulateQ (tableImpl g h) (flaggedBody pke pk sk adv) =
      (fun z => z.1.1) <$>
        fixedTableLoggedRun (simulateQ (keyFixImpl h) (flaggedBody pke pk sk adv))
        g (∅ : (M →ₒ R).QueryCache) := by
  have hproj := GroupModel.LinearFunctional.fixedTableLoggedRun_completeTable_project
    (simulateQ (keyFixImpl h) (flaggedBody pke pk sk adv)) (∅ : (M →ₒ R).QueryCache) g
  rw [completeTable_empty] at hproj
  have hpt : ∀ t, simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn (spec := M →ₒ R) g))
      (keyFixImpl h t) = tableImpl g h t := by
    rintro (n | (m | m))
    · simp [keyFixImpl, tableImpl, unifFwdAnswerImpl]
    · simp [keyFixImpl, tableImpl, unifFwdAnswerImpl]
      rfl
    · simp [keyFixImpl, tableImpl, unifFwdAnswerImpl]
      rfl
  rw [hproj]
  exact (QueryImpl.simulateQ_simulateQ_eq_of_apply hpt _).symm

/-- Step 4b charge: the coin-touch charge of `flaggedBody`, weighted by `ε`, bounds its
worst-case cost. -/
theorem flaggedBody_wcost (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C)
    (pk : PK) (sk : SK) (adv : IND_CCA_Adversary (uKEM pke prf)) {N : ℕ}
    (hN : PFunctor.FreeM.IsChargeBound (flaggedBody pke pk sk adv) coinWeight N) (ε : ℝ≥0∞) :
    WorstCaseCostBound (flaggedBody pke pk sk adv)
      (⟨fun t => (coinWeight t : ℝ≥0∞) * ε⟩ : CostModel (TouchSpec M R K) ℝ≥0∞)
      ((N : ℝ≥0∞) * ε) := by
  let φ : ℕ →+ ℝ≥0∞ :=
    { toFun := fun n => (n : ℝ≥0∞) * ε
      map_zero' := by simp
      map_add' := fun a b => by simp [add_mul] }
  intro p
  have hmap := PFunctor.FreeM.Path.charge_map_addMonoidHom (c := coinWeight) φ
    (flaggedBody pke pk sk adv) p
  have hle : PFunctor.FreeM.Path.charge coinWeight (flaggedBody pke pk sk adv) p ≤ N := by
    simpa using PFunctor.FreeM.Path.charge_le_of_isChargeBound hN p
  change PFunctor.FreeM.Path.charge (φ ∘ coinWeight) (flaggedBody pke pk sk adv) p ≤ _
  rw [hmap]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) zero_le

/-- Step 4b: the key-simulated flagged game has worst-case cost `N * ε` in the target table
costs, where the coin-touch charge of `flaggedBody` is `N`. -/
theorem flaggedBody_keyFix_wcost (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C)
    (pk : PK) (sk : SK) (adv : IND_CCA_Adversary (uKEM pke prf)) (h : M → K) {N : ℕ}
    (hN : PFunctor.FreeM.IsChargeBound (flaggedBody pke pk sk adv) coinWeight N) (ε : ℝ≥0∞) :
    WorstCaseCostBound (simulateQ (keyFixImpl h) (flaggedBody pke pk sk adv))
      (⟨Sum.elim (fun _ => 0) (fun _ : M => ε)⟩ :
        CostModel (unifSpec + (M →ₒ R)) ℝ≥0∞) ((N : ℝ≥0∞) * ε) := by
  refine WorstCaseCostBound.simulateQ (flaggedBody_wcost pke pk sk adv hN ε) (keyFixImpl h) ?_
  rintro (n | (m | m))
  · simpa [keyFixImpl, coinWeight] using
      worstCaseCostBound_query (spec := unifSpec + (M →ₒ R)) (Sum.inl n)
        (⟨Sum.elim (fun _ => 0) (fun _ : M => ε)⟩ :
          CostModel (unifSpec + (M →ₒ R)) ℝ≥0∞)
  · simpa [keyFixImpl, coinWeight] using
      worstCaseCostBound_query (spec := unifSpec + (M →ₒ R)) (Sum.inr m)
        (⟨Sum.elim (fun _ => 0) (fun _ : M => ε)⟩ :
          CostModel (unifSpec + (M →ₒ R)) ℝ≥0∞)
  · simp [keyFixImpl, coinWeight]

/-- Step 4b, fixed key table: with the key table `h` fixed, the flag probability under a uniform
coin table `g` is at most `N * failProb`. -/
theorem flaggedBody_fixedTable_prob_le [Fintype M]
    (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C) (pk : PK) (sk : SK)
    (adv : IND_CCA_Adversary (uKEM pke prf)) (h : M → K) {N : ℕ}
    (hN : PFunctor.FreeM.IsChargeBound (flaggedBody pke pk sk adv) coinWeight N) :
    Pr{let g ← $ᵗ (M → R); let z ← fixedTableLoggedRun (simulateQ (keyFixImpl h)
      (flaggedBody pke pk sk adv)) g ∅}[z.1.1.2 = true]
      ≤ (N : ℝ≥0∞) * failProb pke pk sk := by
  classical
  set oa := simulateQ (keyFixImpl h) (flaggedBody pke pk sk adv) with hoa
  let : MeasurableSpace (((Bool × Bool) × QueryLog (ofFn fun _ : M => R)) ×
    (ofFn fun _ : M => R).QueryCache) := ⊤
  have heq : 𝒟[randomOracleLoggedRun oa (∅ : (M →ₒ R).QueryCache)] =
      𝒟[($ᵗ (M → R) : ProbComp (M → R)) >>= fun g =>
        fixedTableLoggedRun oa g (∅ : (M →ₒ R).QueryCache)] := by
    rw [evalDist_randomOracleLoggedRun_eq_fixedTable_finite oa ∅]
    simp only [completeTable_empty]
  have hcharge := prEvent_randomOracle_le_expectedFreshQueryCharge (R := fun _ : M => R) oa
    (fun a => a.2 = true) (fun t g => pke.decrypt sk (pke.encrypt pk t (g t)) ≠ some t)
    (fun _ => failProb pke pk sk)
    (fun g z hz hev => flaggedBody_trace pke pk sk adv g h z hz hev)
    (by
      intro t g
      refine le_trans (le_of_eq ?_)
        (le_iSup (fun msg : M => Pr{let r ← ($ᵗ R : ProbComp R)}[
          pke.decrypt sk (pke.encrypt pk msg r) ≠ some msg]) t)
      simp only [Function.update_self])
  have hwc := expectedFreshQueryCharge_le_of_worstCaseCostBound (R := fun _ : M => R) oa
    (fun _ => failProb pke pk sk) ((N : ℝ≥0∞) * failProb pke pk sk)
    (flaggedBody_keyFix_wcost pke pk sk adv h hN (failProb pke pk sk))
  calc Pr{let g ← $ᵗ (M → R); let z ← fixedTableLoggedRun oa g ∅}[z.1.1.2 = true]
      = Pr{let z ← randomOracleLoggedRun oa (∅ : (M →ₒ R).QueryCache)}[z.1.1.2 = true] :=
        by simpa using
          ((EvalDistEq.of_evalDist_eq heq).prEvent_eq (fun z => z.1.1.2 = true)).symm
    _ ≤ _ := hcharge
    _ ≤ _ := hwc

/-- Step 4b: for a fixed key pair, the flag probability under uniform tables `g` and `h` is at
most `N * failProb`, where `N` is the total touch count. -/
theorem flaggedBody_prob_le [Fintype M] (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C)
    (pk : PK) (sk : SK) (adv : IND_CCA_Adversary (uKEM pke prf))
    {qH₁ qD₁ qH₂ qD₂ : ℕ} (hq : IND_CCA_MakesAtMostQueries adv qH₁ qD₁ qH₂ qD₂) :
    Pr{let g ← ($ᵗ (M → R) : ProbComp (M → R))
       let h ← ($ᵗ (M → K) : ProbComp (M → K))
       let z ← simulateQ (tableImpl g h) (flaggedBody pke pk sk adv)}[z.2 = true] ≤
      ((qH₁ + qD₁ + 1 + qH₂ + qD₂ : ℕ) : ℝ≥0∞) * failProb pke pk sk := by
  classical
  simp only [flaggedBody_tabled_eq]
  rw [prEvent_bind_bind_swap]
  simpa only [prEvent_norm] using
    prEvent_bind_le_of_forall_le ($ᵗ (M → K))
      (fun b => do
        let a ← $ᵗ (M → R)
        (fun z => z.1.1) <$>
          (simulateQ (keyFixImpl b) (flaggedBody pke pk sk adv)).fixedTableLoggedRun a)
      (fun z => z.2 = true)
      (fun b => by
        simpa only [prEvent_norm] using
          flaggedBody_fixedTable_prob_le pke pk sk adv b (flaggedBody_coinCharge pke pk sk adv hq))

/-- The logged game with the key pair drawn outermost. The uniform tables `g` and `h` are
independent of the key pair, so the draws commute in distribution. -/
theorem loggedFallbackRun_evalDistEq_keygen [Fintype M]
    (adv : IND_CCA_Adversary (uKEM pke prf)) :
    loggedFallbackRun adv =ᵈ
      (pke.keygen >>= fun kp =>
        ($ᵗ (M → R) : ProbComp (M → R)) >>= fun g =>
          ($ᵗ (M → K) : ProbComp (M → K)) >>= fun h =>
            simulateQ (tableImpl g h) (flaggedBody pke kp.1 kp.2 adv)) := by
  have hA : loggedFallbackRun adv =
      ($ᵗ (M → R) : ProbComp (M → R)) >>= fun g =>
        ($ᵗ (M → K) : ProbComp (M → K)) >>= fun h =>
          pke.keygen >>= fun kp =>
            simulateQ (tableImpl g h) (flaggedBody pke kp.1 kp.2 adv) := by
    rw [loggedFallbackRun_eq_tabled]
    unfold flaggedRun flaggedBody
    simp only [simulateQ_bind, simulateQ_tableImpl_liftM_touch, simulateQ_pure]
  have hB : (($ᵗ (M → R) : ProbComp (M → R)) >>= fun g =>
      ($ᵗ (M → K) : ProbComp (M → K)) >>= fun h =>
        pke.keygen >>= fun kp =>
          simulateQ (tableImpl g h) (flaggedBody pke kp.1 kp.2 adv)) =ᵈ
      (pke.keygen >>= fun kp =>
        ($ᵗ (M → R) : ProbComp (M → R)) >>= fun g =>
          ($ᵗ (M → K) : ProbComp (M → K)) >>= fun h =>
            simulateQ (tableImpl g h) (flaggedBody pke kp.1 kp.2 adv)) :=
    (EvalDistEq.bind_right _ fun g =>
      OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans
      (OracleComp.EvalDistEq.bind_bind_swap _ _ _)
  rw [hA]
  exact hB

/-- Touch bound (B): the probability that a touched message is bad is at most `N * δ`, where
`N` counts the hash, decapsulation and challenge touches. -/
theorem touched_bad_le [Fintype M] {δ : ℝ≥0∞} (hδ : pke.deltaCorrect δ)
    (adv : IND_CCA_Adversary (uKEM pke prf))
    {qH₁ qD₁ qH₂ qD₂ : ℕ} (hq : IND_CCA_MakesAtMostQueries adv qH₁ qD₁ qH₂ qD₂) :
    Pr{let z ← loggedFallbackRun adv}[z.2 = true] ≤
      ((qH₁ + qH₂ + qD₁ + qD₂ + 1 : ℕ) : ℝ≥0∞) * δ := by
  classical
  let : MeasurableSpace (PK × SK) := ⊤
  have hδ' : ∫⁻ ks : PK × SK, failProb pke ks.1 ks.2 ∂𝒟[pke.keygen] ≤ δ := by
    unfold AsymmEncAlg.ExplicitCoins.deltaCorrect at hδ
    exact hδ
  have hN : (qH₁ + qD₁ + 1 + qH₂ + qD₂ : ℕ) = qH₁ + qH₂ + qD₁ + qD₂ + 1 := by omega
  refine (EvalDistEq.prEvent_eq (loggedFallbackRun_evalDistEq_keygen adv)
    (fun z => z.2 = true)).trans_le ?_
  rw [prEvent_bind_eq_lintegral_of_discrete pke.keygen
    (fun kp => ($ᵗ (M → R) : ProbComp (M → R)) >>= fun g =>
      ($ᵗ (M → K) : ProbComp (M → K)) >>= fun h =>
        simulateQ (tableImpl g h) (flaggedBody pke kp.1 kp.2 adv)) (fun z => z.2 = true)]
  refine (lintegral_mono (g := fun kp : PK × SK =>
    ((qH₁ + qH₂ + qD₁ + qD₂ + 1 : ℕ) : ℝ≥0∞) * failProb pke kp.1 kp.2) fun kp => ?_).trans ?_
  · have hpt := flaggedBody_prob_le pke kp.1 kp.2 adv hq
    rw [hN] at hpt
    simpa [bind_assoc] using hpt
  · rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
    gcongr

end FujisakiOkamoto.UTransformSecurity

end
