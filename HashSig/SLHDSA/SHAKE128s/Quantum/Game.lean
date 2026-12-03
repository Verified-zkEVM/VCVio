/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Statement.FIPS205
public import HashSig.SLHDSA.SHAKE128s.Statement.Game.QueryBudget
public import VCVio.OracleComp.EvalDist.Sum
public import VCVio.OracleComp.QueryTracking.RandomOracle.FinMOfFn
public import QuantumFoundations.SubInstrument.Relabel
public import VCVio.Quantum.Oracle.Classical
import HashSig.SLHDSA.SHAKE128s.Bridge.SharedExperiment.Recorded

/-!
# Strong unforgeability with a quantum SHAKE oracle

A coherent query applies the bytewise XOR permutation of one finite window of the shared raw
oracle. Its implementation obtains the table entries through the same private ROM cache as
key generation, signing and verification. These internal reads implement one adversary query.
The signer receives a classical request and leaves the adversary's quantum state untouched.
-/

public section

open OracleComp OracleSpec Quantum
open scoped ENNReal

namespace SLHDSA.SHAKE128s.QuantumGame

/-- Raw addresses of length at most `B`, including the empty string. -/
abbrev Address (B : ℕ) := (n : Fin (B + 1)) × (Fin n.val → UInt8)

/-- The exact bytes used as a key in the classical SHAKE table. -/
def Address.bytes {B : ℕ} (x : Address B) : Bytes := List.ofFn x.2

/-- The encoded address has the length stored in the query register. -/
theorem Address.bytes_length {B : ℕ} (x : Address B) : x.bytes.length = x.1.val := by
  simp [Address.bytes]

/-- Every in-window byte string occurs verbatim in the coherent address register. -/
theorem Address.exists_bytes {B : ℕ} (s : Bytes) (h : s.length ≤ B) :
    ∃ x : Address B, x.bytes = s :=
  ⟨⟨⟨s.length, Nat.lt_succ_of_le h⟩, s.get⟩, List.ofFn_get _⟩

/-- Distinct coherent addresses have distinct raw byte encodings. -/
theorem Address.bytes_injective {B : ℕ} : Function.Injective (Address.bytes (B := B)) := by
  rintro ⟨n, a⟩ ⟨m, b⟩ h
  have hn : n = m := Fin.ext (by simpa [Address.bytes] using congrArg List.length h)
  subst m
  exact congrArg (Sigma.mk n) (List.ofFn_injective h)

/-- XOR every byte of the oracle answer into the target. -/
def xorAnswer (a b : FIPS205.Answer) : FIPS205.Answer :=
  Vector.ofFn fun i => a[i.val] ^^^ b[i.val]

/-- XOR by the same answer twice restores the target. -/
theorem xorAnswer_cancel (a b : FIPS205.Answer) : xorAnswer (xorAnswer a b) b = a := by
  ext i hi
  simp [xorAnswer, UInt8.xor_assoc]

/-- The basis permutation of one coherent SHAKE query, on the full 30-byte response. -/
def queryPerm {B : ℕ} (H : Address B → FIPS205.Answer) :
    Equiv.Perm (Address B × FIPS205.Answer) where
  toFun p := (p.1, xorAnswer p.2 (H p.1))
  invFun p := (p.1, xorAnswer p.2 (H p.1))
  left_inv _ := Prod.ext rfl (xorAnswer_cancel ..)
  right_inv _ := Prod.ext rfl (xorAnswer_cancel ..)

/-- Materialize the coherent window by reading the ordinary raw oracle inside its private
simulation. The table itself stays in the interpreter. -/
noncomputable def readWindow (B : ℕ) : OracleComp (Game.World FIPS205.Answer)
    (Address B → FIPS205.Answer) := by
  classical
  let e := Fintype.equivFin (Address B)
  exact (fun t x => t (e x)) <$> Fin.mOfFn _ (fun i =>
    liftM ((Game.World FIPS205.Answer).query (.inr (e.symm i).bytes)))

/-- For every fixed shared raw oracle the coherent gate uses precisely its restriction to the
window, with every output byte retained. -/
theorem readWindow_fixed (B : ℕ) (H : Bytes → FIPS205.Answer) :
    simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn H)) (readWindow B) =
      pure (fun x : Address B => H x.bytes) := by
  classical
  unfold readWindow
  rw [simulateQ_map, simulateQ_fin_mOfFn_pure (g := fun i => H ((Fintype.equivFin _).symm i).bytes)]
  · simp
  · intro i
    rw [simulateQ_spec_query]
    rfl

/-- On a basis input the coherent gate returns all answer bytes and preserves the address. -/
theorem query_basis {B : ℕ} (H : Address B → FIPS205.Answer) (x : Address B) :
    (SubInstrument.relabel (queryPerm H)).post (SubState.basis (x, Vector.replicate _ 0)) () =
      SubState.basis (x, H x) := by
  rw [SubInstrument.post_relabel_basis]
  have h : xorAnswer (Vector.replicate _ 0) (H x) = H x := by
    ext i hi
    simp [xorAnswer]
  change SubState.basis (x, xorAnswer _ _) = _
  rw [h]

/-- Every direct hash input in the classical block fits the byte window, for every possible
reply. Honest FIPS programs can hash inputs beyond that window. -/
@[expose] def Fits {α : Type} (B : ℕ)
    (p : OracleComp (Game.World FIPS205.Answer + Game.SigningSpec) α) : Prop :=
  AllQueriesSatisfy p fun
    | .inl (.inr s) => s.length ≤ B
    | _ => True

/-- The register exposed to a query and the adversary's private spectator register. -/
abbrev Workspace (B : ℕ) (E : Type) := (Address B × FIPS205.Answer) × E

/-- A coherent query transports every matrix entry, including off-diagonal entries between
different addresses and private workspace states. -/
theorem query_matrix {B : ℕ} {E : Type} [Fintype E]
    (H : Address B → FIPS205.Answer) (ρ : SubState (Workspace B E)) (i j : Workspace B E) :
    (((SubInstrument.relabel (queryPerm H)).frame E).post ρ ()).matrix i j =
      ρ.matrix ((i.1.1, xorAnswer i.1.2 (H i.1.1)), i.2)
        ((j.1.1, xorAnswer j.1.2 (H j.1.1)), j.2) := by
  classical
  rw [SubInstrument.frame_relabel, DSubInstrument.matrix_post, SubInstrument.relabel_branch_apply]
  rfl

/-- The adversary program for the FIPS 205 SHAKE-128s game. A classical block uses
`Game.World FIPS205.Answer + Game.SigningSpec` and retains the quantum workspace.
A coherent query applies the window's XOR gate. A local instrument can return a classical
outcome and leave a correlated substate for the continuation. -/
inductive Program (B : ℕ) (E : Type) [Fintype E] : Type 1 where
  | finish (forgery : Game.Forgery)
  | block {α : Type} (calls : OracleComp (Game.World FIPS205.Answer + Game.SigningSpec) α)
      (fits : Fits B calls) (next : α → Program B E)
  | hash (next : Program B E)
  | act {n : ℕ} (op : SubInstrument (Workspace B E) (Workspace B E) (Fin n))
      (next : Fin n → Program B E)

/-- The program makes at most `q` direct hash queries and `s` signing attempts on every
syntactic path. Rejected requests consume the signing cap. The predicate checks every possible
classical block result and local instrument outcome.
For a classical block, reserve both of its query bounds before checking the continuations.
Subdividing the block can refine that split. The experiment records the actual counts. -/
@[expose] def Program.Within {B : ℕ} {E : Type} [Fintype E] : Program B E → ℕ → ℕ → Prop
  | .finish _, _, _ => True
  | .block calls _ k, q, s => ∃ q' ≤ q, ∃ s' ≤ s,
    IsQueryBoundP calls (SignatureAlg.IsHashQuery (hs := Bytes →ₒ FIPS205.Answer)
      (M := Message) (S := Option Bytes)) q' ∧
    IsQueryBoundP calls (SignatureAlg.IsSignQuery (hs := Bytes →ₒ FIPS205.Answer)
      (M := Message) (S := Option Bytes)) s' ∧
    ∀ i, (k i).Within (q - q') (s - s')
  | .hash k, q, s => 0 < q ∧ k.Within (q - 1) s
  | .act _ k, q, s => ∀ i, (k i).Within q s

/-- A program within both caps remains within any larger pair of caps. -/
theorem Program.Within.mono {B : ℕ} {E : Type} [Fintype E] {p : Program B E}
    {q s q' s' : ℕ} (bound : p.Within q s) (hashCap : q ≤ q') (signCap : s ≤ s') :
    p.Within q' s' := by
  induction p generalizing q s q' s' with
  | finish => trivial
  | block calls fits next ih =>
    obtain ⟨hq, hqh, hs, hsh, hhash, hsign, hnext⟩ := bound
    exact ⟨hq, hqh.trans hashCap, hs, hsh.trans signCap, hhash, hsign,
      fun i => ih i (hnext i) (Nat.sub_le_sub_right hashCap _) (Nat.sub_le_sub_right signCap _)⟩
  | hash next ih =>
    exact ⟨bound.1.trans_le hashCap, ih bound.2 (Nat.sub_le_sub_right hashCap _) signCap⟩
  | act op next ih =>
    exact fun i => ih i (bound i) hashCap signCap

/-- One classical signing request, with its answer available before the next quantum step. -/
def Program.sign {B : ℕ} {E : Type} [Fintype E] (msg : Message)
    (next : Option Bytes → Program B E) : Program B E :=
  .block (liftM ((Game.World FIPS205.Answer + Game.SigningSpec).query (.inr msg)))
    (by apply (allQueriesSatisfy_query_iff ..).2; trivial) next

/-- Signing consumes one signing attempt and preserves the direct hash budget. The remaining
budget applies to every reply, including rejection. -/
theorem Program.within_sign_iff {B : ℕ} {E : Type} [Fintype E]
    (msg : Message) (next : Option Bytes → Program B E) (q s : ℕ) :
    (Program.sign msg next).Within q s ↔ 0 < s ∧ ∀ reply, (next reply).Within q (s - 1) := by
  simp only [Program.sign, Program.Within, isQueryBoundP_query_iff,
    SignatureAlg.IsHashQuery, SignatureAlg.IsSignQuery, false_implies, true_implies, true_and]
  constructor
  · rintro ⟨q', _, s', hs', hpos, hnext⟩
    exact ⟨hpos.trans_le hs', fun reply =>
      (hnext reply).mono (Nat.sub_le _ _) (Nat.sub_le_sub_left hpos s)⟩
  · rintro ⟨hs, hnext⟩
    exact ⟨0, Nat.zero_le q, 1, hs, Nat.zero_lt_one, by simpa only [Nat.sub_zero]⟩

/-- The public-key-dependent program starts in an oracle-independent quantum state. -/
structure Adversary (B : ℕ) (E PK : Type) [Fintype E] where
  /-- Initial substate on the query registers and private memory. -/
  initial : SubState (Workspace B E)
  /-- Choose the adaptive program after receiving the public key. -/
  main : PK → Program B E

/-- Private lazy table shared by every phase. -/
abbrev Cache := (Bytes →ₒ FIPS205.Answer).QueryCache
/-- Public experiment outcome with the source-resolved cost vector. -/
abbrev Result := Game.Outcome × Unforgeability.QueryCounts

/-- Continue a classical phase with its updated shared cache, averaging its private coins and
fresh oracle cells. -/
noncomputable def observe {α : Type} (c : Cache) (p : OracleComp (Game.World FIPS205.Answer) α)
    (f : α → Cache → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' z, Pr{let y ← (simulateQ (RandomOracleModel.impl Bytes FIPS205.Answer) p).run c}[y = z] *
    f z.1 z.2

private theorem observe_bind {α β : Type} (c : Cache) (p : OracleComp (Game.World FIPS205.Answer) α)
    (k : α → OracleComp (Game.World FIPS205.Answer) β) (f : β → Cache → ℝ≥0∞) :
    observe c (p >>= k) f = observe c p (fun x d => observe d (k x) f) := by
  unfold observe
  rw [simulateQ_bind, StateT.run_bind, tsum_prEvent_bind_mul]

private theorem observe_pure {α : Type} (c : Cache) (x : α) (f : α → Cache → ℝ≥0∞) :
    observe c (pure x) f = f x c := by
  unfold observe
  simp only [simulateQ_pure, StateT.run_pure]
  exact tsum_prEvent_pure_mul (x, c) (fun z => f z.1 z.2)

/-- Evaluate from the actual substate and the ongoing signing log. The phase counts direct
queries and signing calls separately. Its total hash count also includes signer-internal work.
Final verification uses the same cache and the same source-count projection as the ROM game. -/
noncomputable def Program.eval {B : ℕ} {E PK SK : Type} [Fintype E] [DecidableEq E]
    (scheme : Game.ExternalScheme FIPS205.Answer PK SK) (keys : SK × PK) (keygen : ℕ)
    (event : Result → ℝ≥0∞) :
    Program B E → Cache → Game.SigningLog → Game.Counts → ℕ → SubState (Workspace B E) → ℝ≥0∞
  | .finish g, c, signed, counts, total, ρ =>
    observe c (Game.countAllHashes (Game.countQueries
      (fun i => Game.Counts.single .verification (Game.hashCost i))
      (scheme.verify keys.2 g.message g.signature))) fun z _ =>
      let out : Game.Outcome := ⟨g, signed, z.1.1, counts + z.1.2⟩
      ENNReal.ofReal ρ.matrix.trace.re * event (out, Game.sourceCounts out keygen (total + z.2))
  | .block calls _ next, c, signed, counts, total, ρ =>
    observe c (Game.countAllHashes (Game.runPhase scheme keys.1 calls signed)) fun z d =>
      (next z.1.1.1).eval scheme keys keygen event d z.1.2 (counts + z.1.1.2) (total + z.2) ρ
  | .hash next, c, signed, counts, total, ρ =>
    observe c (readWindow B) fun H d =>
      next.eval scheme keys keygen event d signed (counts + Game.Counts.single .hash 1) (total + 1)
        (((SubInstrument.relabel (queryPerm H)).frame E).post ρ ())
  | .act op next, c, signed, counts, total, ρ =>
    ∑ i, (next i).eval scheme keys keygen event c signed counts total (op.post ρ i)

/-- Probability-weighted observation of the forgery, ordered signing log and all five source
counters. Every phase starts from the cache left by the preceding phase. -/
noncomputable def experiment {B : ℕ} {E PK SK : Type} [Fintype E] [DecidableEq E]
    (scheme : Game.ExternalScheme FIPS205.Answer PK SK) (adv : Adversary B E PK)
    (event : Result → ℝ≥0∞) : ℝ≥0∞ :=
  observe ∅ (Game.countAllHashes scheme.keygen) fun z c =>
    (adv.main z.1.2).eval scheme z.1 z.2 event c [] 0 0 adv.initial

private theorem observe_le_const {α : Type} (c : Cache)
    (p : OracleComp (Game.World FIPS205.Answer) α)
    {f : α → Cache → ℝ≥0∞} {m : ℝ≥0∞} (hf : ∀ a d, f a d ≤ m) : observe c p f ≤ m := by
  let run := (simulateQ (RandomOracleModel.impl Bytes FIPS205.Answer) p).run c
  unfold observe
  calc
    _ ≤ ∑' z, Pr{let y ← run}[y = z] * m :=
      tsum_le_tsum fun z => mul_le_mul le_rfl (hf z.1 z.2) bot_le bot_le
    _ = _ := by rw [ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]

/-- A bounded event consumes at most the incoming trace, including for non-lossless local
instruments and adaptive signing. -/
theorem Program.eval_le_trace {B : ℕ} {E PK SK : Type} [Fintype E] [DecidableEq E]
    (scheme : Game.ExternalScheme FIPS205.Answer PK SK) (keys : SK × PK) (kg : ℕ)
    (f : Result → ℝ≥0∞) (hf : ∀ z, f z ≤ 1) (p : Program B E)
    (c : Cache) (log : Game.SigningLog) (q : Game.Counts) (t : ℕ) (ρ : SubState (Workspace B E)) :
    p.eval scheme keys kg f c log q t ρ ≤ ENNReal.ofReal ρ.matrix.trace.re := by
  induction p generalizing c log q t ρ with
  | finish g =>
    exact observe_le_const _ _ fun z _ => mul_le_of_le_one_right' (hf _)
  | block calls fits k ih =>
    exact observe_le_const _ _ fun z d => ih z.1.1.1 d _ _ _ ρ
  | hash k ih =>
    apply observe_le_const
    intro H d
    exact (ih d _ _ _ _).trans (ENNReal.ofReal_le_ofReal
      (((SubInstrument.relabel (queryPerm H)).frame E).trace_re_branch_apply_le () ρ.posSemidef))
  | act op k ih =>
    refine (Finset.sum_le_sum (fun i _ => ih i c log q t (op.post ρ i))).trans ?_
    simp only [DSubInstrument.matrix_post]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => op.trace_re_branch_apply_nonneg i ρ.posSemidef)]
    exact ENNReal.ofReal_le_ofReal (op.sum_trace_re_le Finset.univ ρ.posSemidef)

/-- The probability of any event is at most one. -/
theorem experiment_le_one {B : ℕ} {E PK SK : Type} [Fintype E] [DecidableEq E]
    (scheme : Game.ExternalScheme FIPS205.Answer PK SK) (a : Adversary B E PK)
    (f : Result → ℝ≥0∞) (hf : ∀ z, f z ≤ 1) : experiment scheme a f ≤ 1 := by
  apply observe_le_const
  intro z c
  exact ((a.main z.1.2).eval_le_trace scheme z.1 z.2 f hf c [] 0 0 a.initial).trans
    ((ENNReal.ofReal_le_ofReal a.initial.trace_re_le_one).trans_eq ENNReal.ofReal_one)

/-- The unconditional probability that the submitted forgery wins the FIPS 205 game.
A fresh signature on a previously signed request can win. -/
noncomputable def advantage {B : ℕ} {E : Type} [Fintype E] [DecidableEq E]
    (adv : Adversary B E (SLHDSA.PublicKeyCore FIPS205.core)) : ℝ≥0∞ :=
  experiment FIPS205.scheme adv (fun z => if Game.Wins z.1 then 1 else 0)

/-- The advantage observes the indicator of the winning event in the FIPS 205 experiment. -/
theorem advantage_eq_experiment {B : ℕ} {E : Type} [Fintype E] [DecidableEq E]
    (adv : Adversary B E (SLHDSA.PublicKeyCore FIPS205.core)) :
    advantage adv = experiment FIPS205.scheme adv (fun z => if Game.Wins z.1 then 1 else 0) := by
  unfold advantage
  rfl

/-- The classical strategy uses the ordinary basis-read interface throughout. The signer and
final verifier use the shared raw table. -/
noncomputable def ofClassical {B : ℕ} {PK : Type} (a : Game.Adversary FIPS205.Answer PK)
    (fits : ∀ pk, Fits B (a.main pk)) : Adversary B Unit PK where
  initial := SubState.basis ((⟨0, fun i => Fin.elim0 i⟩, Vector.replicate _ 0), ())
  main pk := .block (a.main pk) (fits pk) .finish

/-- A bounded classical adversary has exactly the same two syntactic budget obligations under
the embedding. Honest hash calls are tracked separately in the complete game output. -/
theorem within_ofClassical_iff {B : ℕ} {PK : Type} (a : Game.Adversary FIPS205.Answer PK)
    (fits : ∀ pk, Fits B (a.main pk)) (pk : PK) (q s : ℕ) :
    ((ofClassical a fits).main pk).Within q s ↔
      IsQueryBoundP (a.main pk) (SignatureAlg.IsHashQuery (hs := Bytes →ₒ FIPS205.Answer)
        (M := Message) (S := Option Bytes)) q ∧
      IsQueryBoundP (a.main pk) (SignatureAlg.IsSignQuery (hs := Bytes →ₒ FIPS205.Answer)
        (M := Message) (S := Option Bytes)) s := by
  constructor
  · rintro ⟨_, hq, _, hs, a, b, _⟩
    exact ⟨a.mono hq, b.mono hs⟩
  · rintro ⟨hh, hs⟩
    exact ⟨q, le_rfl, s, le_rfl, hh, hs, fun _ => trivial⟩

private theorem countHashes_pure {α : Type} (a : α) :
    Game.countAllHashes (pure a : OracleComp (Game.World FIPS205.Answer) α) = pure (a, 0) := by
  simp [Game.countAllHashes]

private theorem countHashes_bind {α β : Type} (p : OracleComp (Game.World FIPS205.Answer) α)
    (k : α → OracleComp (Game.World FIPS205.Answer) β) :
    Game.countAllHashes (p >>= k) = do
      let first ← Game.countAllHashes p
      let last ← Game.countAllHashes (k first.1)
      return (last.1, first.2 + last.2) := by
  simp [Game.countAllHashes, SignatureAlg.SigningView.costed_bind, Prod.map_def]

private theorem countHashes_read (x : Bytes) :
    let read : OracleComp (Game.World FIPS205.Answer) FIPS205.Answer :=
      liftM ((Game.World FIPS205.Answer).query (.inr x))
    Game.countAllHashes read = (read >>= fun y => pure (y, 1)) := by
  dsimp only
  rw [Game.countAllHashes, SignatureAlg.SigningView.costed_query]
  simp [Game.hashCost, RandomOracleModel.hashCost, Prod.map]

/-- A signing transition preserves the entire incoming quantum substate. Every signature answer
extends the log, charges one signing request, and carries the signer's actual raw hash count. -/
theorem Program.eval_sign {B : ℕ} {E PK SK : Type} [Fintype E] [DecidableEq E]
    (scheme : Game.ExternalScheme FIPS205.Answer PK SK) (keys : SK × PK) (kg : ℕ)
    (f : Result → ℝ≥0∞) (m : Message) (next : Option Bytes → Program B E)
    (c : Cache) (log : Game.SigningLog) (k : Game.Counts) (t : ℕ) (ρ : SubState (Workspace B E)) :
    (Program.sign m next).eval scheme keys kg f c log k t ρ =
      observe c (Game.countAllHashes (scheme.sign keys.1 m)) fun z d =>
        (next z.1).eval scheme keys kg f d (log ++ [⟨m, z.1⟩])
          (k + Game.Counts.single .signing 1) (t + z.2) ρ := by
  simp only [Program.sign, Program.eval, Game.runPhase_query_sign, map_eq_bind_pure_comp,
    countHashes_bind, countHashes_pure, observe_bind, observe_pure, add_zero, Function.comp_apply,
    pure_bind]

/-- Equality for every joint observation of the forgery, complete signing transcript,
verification decision and all five counters. -/
theorem experiment_ofClassical {B : ℕ} {PK SK : Type}
    (scheme : Game.ExternalScheme FIPS205.Answer PK SK) (a : Game.Adversary FIPS205.Answer PK)
    (fits : ∀ pk, Fits B (a.main pk)) (f : Result → ℝ≥0∞) :
    experiment scheme (ofClassical a fits) f =
      ∑' z, Pr{let y ← Game.runBySource scheme a}[y = z] * f z := by
  classical
  unfold Game.runBySource RandomOracleModel.run
  rw [StateT.run'_eq, tsum_prEvent_map_mul]
  change _ = observe ∅ (Game.experimentBySource scheme a) (fun z _ => f z)
  rw [Game.experimentBySource_eq_countAllHashes, observe_bind]
  unfold experiment
  apply congrArg (observe ∅ (Game.countAllHashes scheme.keygen))
  funext z c
  rcases z with ⟨⟨sk, pk⟩, kg⟩
  dsimp only
  rw [Game.afterKeygen_eq_runPhase]
  simp only [ofClassical, Program.eval, SubState.trace_basis, Complex.one_re, ENNReal.ofReal_one,
    one_mul, zero_add, countHashes_bind, countHashes_pure, observe_bind, observe_pure, add_zero]

/-- The classical FIPS adversary has the same strong-forgery probability under the embedding
when its direct hash inputs fit the byte window. -/
theorem advantage_ofClassical {B : ℕ}
    (a : Game.Adversary FIPS205.Answer (SLHDSA.PublicKeyCore FIPS205.core))
    (fits : ∀ pk, Fits B (a.main pk)) :
    advantage (ofClassical a fits) = (Game.securityGame FIPS205.scheme).advantage () a := by
  classical
  rw [advantage, experiment_ofClassical]
  simp only [SecurityGame.advantage, Game.securityGame, prEvent_map]
  rw [prEvent_eq_tsum_ite]
  apply tsum_congr
  intro z
  by_cases h : Game.Wins z.1 <;> simp [h]

end SLHDSA.SHAKE128s.QuantumGame
